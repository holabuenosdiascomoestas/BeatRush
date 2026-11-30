#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
BeatRush  ·  juego de ritmo estilo Friday Night Funkin' con canciones de YouTube
"""
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import wave
import zlib
from pathlib import Path

os.environ.setdefault("PYGAME_HIDE_SUPPORT_PROMPT", "1")
os.environ.setdefault("SDL_VIDEO_ALLOW_SCREENSAVER", "1")

try:
    import numpy as np
    import pygame
    import yt_dlp
except ImportError as e:
    sys.exit(
        f"Falta la librería '{e.name}'. Instala todo con:\n"
        f"    pip install pygame numpy yt-dlp"
    )

from numpy.lib.stride_tricks import sliding_window_view

# ════════════════════════════════════════════════════════════════════
#  CONSTANTES
# ════════════════════════════════════════════════════════════════════
try:
    BASE = Path(__file__).resolve().parent
except NameError:
    BASE = Path(sys.argv[0]).resolve().parent if sys.argv and sys.argv[0] else Path.cwd()

CACHE = BASE / "canciones_cache"
AJUSTES_PATH = BASE / "ajustes.json"
INDICE_PATH = CACHE / "indice.json"
BGM_MENU_PATH = CACHE / "_bgm_menu.wav"
BGM_CARGA_PATH = CACHE / "_bgm_cargando.wav"
SFX_CUENTA_PATH = CACHE / "_sfx_cuenta.wav"
SFX_GO_PATH = CACHE / "_sfx_go.wav"

ANCHO_BASE, ALTO_BASE = 1280, 720
FPS = 120
LEAD_IN = 3.0
MAX_DURACION = 20 * 60
MAX_DURACION_CANCION = 10 * 60
MAX_HISTORIAL_BUSQUEDA = 8
RECEPTOR_Y = 110

# Flechas sostenidas (hold notes)
HOLD_MIN_DUR = 0.35
HOLD_MAX_DUR = 1.10
HOLD_PROB = 0.24
HOLD_TICK_S = 0.08
HOLD_PTS_TICK = 25
HOLD_VIDA_TICK = 0.4
HOLD_GRACE_S = 0.14

# Análisis de audio
SR = 22050
N_FFT = 1024
HOP = 256
N_BANDAS = 12

DIFICULTADES = {
    "Fácil":   dict(nps=1.2, hueco=0.45, acordes=False, dano=3.5),
    "Normal":  dict(nps=2.2, hueco=0.30, acordes=False, dano=5.0),
    "Difícil": dict(nps=3.4, hueco=0.20, acordes=False, dano=6.5),
    "Extremo": dict(nps=5.0, hueco=0.13, acordes=True,  dano=8.0),
}
NOMBRES_DIF = list(DIFICULTADES)

JUICIOS = [
    ("SICK!!", 0.045, 350, 2.5, 1.00, (90, 220, 255)),
    ("GOOD",   0.090, 200, 1.5, 0.75, (120, 255, 120)),
    ("BAD",    0.135, 100, 0.3, 0.50, (255, 200, 90)),
    ("SHIT",   0.160, 50, -1.0, 0.25, (255, 130, 90)),
]
VENTANA_MAX = 0.160

CARRILES = {
    4: [
        ("izq", (255, 85, 165)),
        ("abajo", (64, 212, 255)),
        ("arriba", (72, 235, 130)),
        ("der", (255, 72, 92)),
    ],
    6: [
        ("izq", (255, 85, 165)),
        ("arriba", (72, 235, 130)),
        ("der", (255, 72, 92)),
        ("izq", (255, 205, 70)),
        ("abajo", (64, 212, 255)),
        ("der", (110, 145, 255)),
    ],
}
ANCHO_CARRIL = {4: 112, 6: 96}
TAM_FLECHA = {4: 92, 6: 80}
ANGULO = {"arriba": 0, "der": 90, "abajo": 180, "izq": 270}
FLECHA = [
    (0, -1.0),
    (1.0, 0),
    (0.45, 0),
    (0.45, 1.0),
    (-0.45, 1.0),
    (-0.45, 0),
    (-1.0, 0),
]

K = pygame
PRESETS = {
    4: [
        ("D F J K", [K.K_d, K.K_f, K.K_j, K.K_k]),
        ("Flechas", [K.K_LEFT, K.K_DOWN, K.K_UP, K.K_RIGHT]),
        ("A S W D", [K.K_a, K.K_s, K.K_w, K.K_d]),
    ],
    6: [
        ("S D F J K L", [K.K_s, K.K_d, K.K_f, K.K_j, K.K_k, K.K_l]),
        ("A S D J K L", [K.K_a, K.K_s, K.K_d, K.K_j, K.K_k, K.K_l]),
        ("Z X C , . /", [K.K_z, K.K_x, K.K_c, K.K_COMMA, K.K_PERIOD, K.K_SLASH]),
    ],
}

# Paleta estilo Apple Dark / Apple Music
BG = (11, 12, 16)
SUPERFICIE = (22, 24, 34)
SUPERFICIE_SEL = (36, 39, 56)
BORDE_SUTIL = (44, 48, 66)
ACENTO_APPLE = (250, 35, 59)
ACENTO_ROSA = (255, 107, 129)
BLANCO = (245, 245, 250)
GRIS = (145, 150, 170)
AMARILLO = (255, 214, 70)
VERDE_APPLE = (52, 199, 89)


# ════════════════════════════════════════════════════════════════════
#  MÚSICA DE FONDO Y SFX PROCEDURALES (MENÚ, CARGA Y 3, 2, 1)
# ════════════════════════════════════════════════════════════════════
def _escribir_wav_estereo(ruta, izq, der, sr=44100):
    izq = np.clip(izq, -0.92, 0.92)
    der = np.clip(der, -0.92, 0.92)
    estereo = np.empty(len(izq) * 2, dtype=np.int16)
    estereo[0::2] = (izq * 32767.0).astype(np.int16)
    estereo[1::2] = (der * 32767.0).astype(np.int16)
    with wave.open(str(ruta), "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(estereo.tobytes())


def asegurar_audio_sistema():
    """Genera loops musicales para menú y carga, además de SFX para la cuenta atrás."""
    CACHE.mkdir(parents=True, exist_ok=True)
    sr = 44100

    if not BGM_MENU_PATH.exists() or BGM_MENU_PATH.stat().st_size < 1024:
        bpm = 126.0
        beat = 60.0 / bpm
        dur = beat * 32.0
        t = np.arange(int(sr * dur), dtype=np.float64) / sr
        b_pos = t / beat
        b_frac = b_pos - np.floor(b_pos)
        step8 = np.floor(b_pos * 2.0).astype(int)

        chords = [
            (174.61, 220.00, 261.63, 329.63),
            (196.00, 246.94, 293.66, 329.63),
            (164.81, 196.00, 246.94, 293.66),
            (220.00, 261.63, 329.63, 392.00),
        ]
        bar = (np.floor(b_pos / 4.0).astype(int)) % len(chords)

        bass_notes = [87.31, 98.00, 82.41, 110.00]
        bass_f = np.array([bass_notes[b] for b in bar], dtype=np.float64)
        bass_env = np.exp(-b_frac * 4.5) * (0.65 + 0.35 * ((np.floor(b_pos * 2).astype(int) % 2) == 0))
        bass = np.sin(2.0 * np.pi * bass_f * t) * bass_env * 0.22

        pad = np.zeros_like(t)
        for idx_n in range(4):
            freqs = np.array([c[idx_n] for c in chords], dtype=np.float64)[bar]
            pad += (0.7 * np.sin(2.0 * np.pi * freqs * t) + 0.3 * np.sin(2.0 * np.pi * freqs * 2.0 * t)) * 0.045

        mel_seq = [
            523.25, 0.0, 659.25, 587.33, 523.25, 440.00, 523.25, 587.33,
            587.33, 0.0, 659.25, 783.99, 659.25, 587.33, 493.88, 587.33,
            493.88, 0.0, 587.33, 659.25, 587.33, 493.88, 392.00, 493.88,
            523.25, 0.0, 659.25, 783.99, 880.00, 783.99, 659.25, 587.33,
        ]
        mel_f = np.array([mel_seq[s % len(mel_seq)] for s in step8], dtype=np.float64)
        half_frac = (b_pos * 2.0) - np.floor(b_pos * 2.0)
        mel_env = np.where(mel_f > 0, np.exp(-half_frac * 5.2), 0.0)
        mel = (
            np.sin(2.0 * np.pi * mel_f * t) * 0.75
            + np.sin(2.0 * np.pi * mel_f * 2.0 * t) * 0.25
        ) * mel_env * 0.11

        hat_frac = (b_pos * 4.0) - np.floor(b_pos * 4.0)
        hat_env = np.exp(-hat_frac * 28.0) * (0.25 + 0.75 * ((np.floor(b_pos * 2.0).astype(int) % 2) == 1))
        rng_h = np.random.default_rng(7)
        noise = rng_h.uniform(-1.0, 1.0, size=len(t))
        hat = noise * hat_env * 0.035

        mix = bass + pad + mel + hat
        _escribir_wav_estereo(BGM_MENU_PATH, mix * 0.96, mix * 1.04, sr)

    if not BGM_CARGA_PATH.exists() or BGM_CARGA_PATH.stat().st_size < 1024:
        bpm = 136.0
        beat = 60.0 / bpm
        dur = beat * 16.0
        t = np.arange(int(sr * dur), dtype=np.float64) / sr
        b_pos = t / beat
        six_frac = (b_pos * 4.0) - np.floor(b_pos * 4.0)
        step16 = np.floor(b_pos * 4.0).astype(int)

        arp_notes = [
            261.63, 329.63, 392.00, 523.25,
            293.66, 349.23, 440.00, 587.33,
            329.63, 392.00, 493.88, 659.25,
            349.23, 440.00, 523.25, 698.46,
        ]
        arp_f = np.array([arp_notes[s % len(arp_notes)] for s in step16], dtype=np.float64)
        arp_env = np.exp(-six_frac * 6.5)
        arp = (
            np.sin(2.0 * np.pi * arp_f * t) * 0.65
            + np.sin(2.0 * np.pi * arp_f * 1.5 * t) * 0.20
            + np.sin(2.0 * np.pi * arp_f * 2.0 * t) * 0.15
        ) * arp_env * 0.13

        b_frac = b_pos - np.floor(b_pos)
        pulse_f = np.where(np.floor(b_pos / 4.0).astype(int) % 2 == 0, 130.81, 146.83)
        pulse = np.sin(2.0 * np.pi * pulse_f * t) * np.exp(-b_frac * 5.5) * 0.15

        spark_f = np.where((np.floor(b_pos * 0.5).astype(int) % 2) == 0, 1046.50, 1174.66)
        half_f = (b_pos * 0.5) - np.floor(b_pos * 0.5)
        spark = np.sin(2.0 * np.pi * spark_f * t) * np.exp(-half_f * 3.8) * 0.05

        mix = arp + pulse + spark
        _escribir_wav_estereo(BGM_CARGA_PATH, mix * 1.03, mix * 0.97, sr)

    if not SFX_CUENTA_PATH.exists() or SFX_CUENTA_PATH.stat().st_size < 512:
        t_c = np.arange(int(sr * 0.14), dtype=np.float64) / sr
        env_c = np.exp(-t_c * 26.0) * np.minimum(1.0, t_c / 0.004)
        onda_c = (
            0.65 * np.sin(2.0 * np.pi * 660.0 * t_c)
            + 0.35 * np.sin(2.0 * np.pi * 990.0 * t_c)
        ) * env_c * 0.45
        _escribir_wav_estereo(SFX_CUENTA_PATH, onda_c, onda_c, sr)

    if not SFX_GO_PATH.exists() or SFX_GO_PATH.stat().st_size < 512:
        t_g = np.arange(int(sr * 0.22), dtype=np.float64) / sr
        env_g = np.exp(-t_g * 16.0) * np.minimum(1.0, t_g / 0.004)
        onda_g = (
            0.50 * np.sin(2.0 * np.pi * 880.0 * t_g)
            + 0.30 * np.sin(2.0 * np.pi * 1174.66 * t_g)
            + 0.20 * np.sin(2.0 * np.pi * 1318.51 * t_g)
        ) * env_g * 0.50
        _escribir_wav_estereo(SFX_GO_PATH, onda_g, onda_g, sr)


# ════════════════════════════════════════════════════════════════════
#  AJUSTES, HISTORIAL E ÍNDICE
# ════════════════════════════════════════════════════════════════════
def ajustes_por_defecto():
    return {
        "modo": 4,
        "dificultad": "Normal",
        "velocidad": 5,
        "volumen": 0.8,
        "offset_ms": 0,
        "ghost": True,
        "pantalla_completa": False,
        "teclas": {"4": list(PRESETS[4][0][1]), "6": list(PRESETS[6][0][1])},
        "historial_canciones": [],
    }


def _sanear_historial(raw):
    if not isinstance(raw, list):
        return []
    limpio = []
    vistos = set()
    for item in raw:
        if not isinstance(item, dict):
            continue
        titulo = str(item.get("titulo") or "").strip()
        url = str(item.get("url") or "").strip()
        vid = str(item.get("id") or "").strip()
        if not titulo and not url:
            continue
        clave = vid or url or titulo.lower()
        if clave in vistos:
            continue
        vistos.add(clave)
        limpio.append({
            "id": vid or None,
            "titulo": titulo or "Canción",
            "canal": str(item.get("canal") or ""),
            "duracion": item.get("duracion"),
            "url": url or (f"https://www.youtube.com/watch?v={vid}" if vid else ""),
            "es_cancion": True,
        })
        if len(limpio) >= MAX_HISTORIAL_BUSQUEDA:
            break
    return limpio


def cargar_ajustes():
    aj = ajustes_por_defecto()
    try:
        datos = json.loads(AJUSTES_PATH.read_text(encoding="utf-8"))
        if datos.get("modo") in (4, 6):
            aj["modo"] = datos["modo"]
        if datos.get("dificultad") in DIFICULTADES:
            aj["dificultad"] = datos["dificultad"]
        aj["velocidad"] = max(1, min(10, int(datos.get("velocidad", aj["velocidad"]))))
        aj["volumen"] = max(0.0, min(1.0, float(datos.get("volumen", aj["volumen"]))))
        aj["offset_ms"] = max(-300, min(300, int(datos.get("offset_ms", 0))))
        aj["ghost"] = bool(datos.get("ghost", True))
        aj["pantalla_completa"] = bool(datos.get("pantalla_completa", False))
        for m in ("4", "6"):
            t = datos.get("teclas", {}).get(m)
            if isinstance(t, list) and len(t) == int(m) and all(isinstance(x, int) for x in t):
                aj["teclas"][m] = t
        aj["historial_canciones"] = _sanear_historial(datos.get("historial_canciones"))
    except Exception:
        pass
    return aj


def guardar_ajustes(aj):
    try:
        AJUSTES_PATH.write_text(json.dumps(aj, indent=2, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass


def registrar_en_historial(aj, video):
    if not video:
        return
    titulo = str(video.get("titulo") or "").strip()
    url = str(video.get("url") or "").strip()
    vid = str(video.get("id") or "").strip()
    if not titulo and not url and not vid:
        return
    entrada = {
        "id": vid or None,
        "titulo": titulo or "Canción de YouTube",
        "canal": str(video.get("canal") or ""),
        "duracion": video.get("duracion"),
        "url": url or (f"https://www.youtube.com/watch?v={vid}" if vid else ""),
        "es_cancion": True,
    }
    actual = _sanear_historial(aj.get("historial_canciones"))
    clave = entrada["id"] or entrada["url"] or entrada["titulo"].lower()
    filtrada = [
        item for item in actual
        if (item.get("id") or item.get("url") or item.get("titulo", "").lower()) != clave
    ]
    aj["historial_canciones"] = ([entrada] + filtrada)[:MAX_HISTORIAL_BUSQUEDA]
    guardar_ajustes(aj)


def eliminar_de_historial(aj, indice_item):
    actual = _sanear_historial(aj.get("historial_canciones"))
    if 0 <= indice_item < len(actual):
        actual.pop(indice_item)
        aj["historial_canciones"] = actual
        guardar_ajustes(aj)
    return actual


def cargar_indice():
    try:
        data = json.loads(INDICE_PATH.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def guardar_indice(indice):
    try:
        CACHE.mkdir(parents=True, exist_ok=True)
        INDICE_PATH.write_text(json.dumps(indice, indent=2, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass


# ════════════════════════════════════════════════════════════════════
#  UTILIDADES
# ════════════════════════════════════════════════════════════════════
def _sin_ventana():
    return {"creationflags": 0x08000000} if os.name == "nt" else {}


def fmt_dur(seg):
    if not seg:
        return "?"
    seg = int(seg)
    h, r = divmod(seg, 3600)
    m, s = divmod(r, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def limpiar_error(e):
    msg = re.sub(r"\x1b\[[0-9;]*m", "", str(e)).replace("ERROR: ", "").strip()
    return (msg or e.__class__.__name__)[:400]


def extraer_id(texto):
    m = re.search(r"(?:v=|youtu\.be/|shorts/|embed/|live/)([\w-]{11})", texto)
    return m.group(1) if m else None


def ajustar(fuente, s, ancho):
    s = str(s or "")
    if fuente.size(s)[0] <= ancho:
        return s
    while s and fuente.size(s + "...")[0] > ancho:
        s = s[:-1]
    return s + "..."


def partir(fuente, s, ancho):
    lineas, actual = [], ""
    for palabra in str(s or "").split():
        prueba = (actual + " " + palabra).strip()
        if fuente.size(prueba)[0] <= ancho:
            actual = prueba
        else:
            if actual:
                lineas.append(actual)
            actual = palabra
    if actual:
        lineas.append(actual)
    return lineas or [""]


def portapapeles():
    try:
        if not pygame.scrap.get_init():
            pygame.scrap.init()
        if hasattr(pygame.scrap, "get_text"):
            t = pygame.scrap.get_text()
            if t:
                return t
        for tipo in ("text/plain;charset=utf-8", "text/plain", "UTF8_STRING", "TEXT"):
            try:
                d = pygame.scrap.get(tipo)
            except Exception:
                continue
            if d:
                return d.decode("utf-8", "ignore").replace("\x00", "")
    except Exception:
        pass
    try:
        r = subprocess.run(
            [
                sys.executable,
                "-c",
                "import tkinter as t;r=t.Tk();r.withdraw();print(r.clipboard_get(),end='')",
            ],
            capture_output=True,
            text=True,
            timeout=4,
            **_sin_ventana(),
        )
        return r.stdout
    except Exception:
        return ""


# ════════════════════════════════════════════════════════════════════
#  YOUTUBE: FILTRO DE CANCIONES, BÚSQUEDA, DESCARGA, CONVERSIÓN
# ════════════════════════════════════════════════════════════════════
def ffmpeg_exe():
    exe = shutil.which("ffmpeg")
    if exe:
        return exe
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None


def es_cancion_youtube(entry):
    if not entry or not entry.get("id"):
        return False
    if entry.get("is_live"):
        return False

    dur = entry.get("duration")
    if dur is not None and dur > MAX_DURACION_CANCION:
        return False

    titulo = (entry.get("title") or "").lower()
    canal = (entry.get("channel") or entry.get("uploader") or "").lower()
    categorias = [str(c).lower() for c in (entry.get("categories") or [])]

    palabras_no_cancion = (
        "full album", "album completo", "1 hour", "1h mix", "2 hour", "3 hour",
        "compilation", "megamix", "podcast", "reaction", "tutorial", "gameplay",
        "walkthrough", "review", "unboxing", "audiobook", "audiolibro",
    )
    if any(p in titulo for p in palabras_no_cancion):
        return False

    tiene_track = bool(entry.get("track"))
    tiene_artista = bool(entry.get("artist"))
    tiene_album = bool(entry.get("album"))
    es_categoria_musica = "music" in categorias or "música" in categorias
    es_topic = canal.endswith(" - topic") or "official artist" in canal

    pistas_musicales_texto = (
        "official audio", "official music video", "music video", "official lyric video",
        "lyrics", "letra", "lyric", "cover", "remix", "instrumental", "feat.",
        "ft.", "prod.", "official video", "song", "canción",
    )
    tiene_pista_musical = any(p in titulo or p in canal for p in pistas_musicales_texto)
    tiene_guion_artista = (" - " in titulo) and (dur is None or dur <= 8 * 60)

    return bool(
        tiene_track
        or tiene_artista
        or tiene_album
        or es_categoria_musica
        or es_topic
        or tiene_pista_musical
        or tiene_guion_artista
    )


def _formatear_entrada_cancion(e, filtrada_oficial):
    artista = e.get("artist") or ""
    pista = e.get("track") or e.get("title") or "(sin título)"
    if artista and pista.lower() not in artista.lower() and "-" not in pista:
        titulo_mostrado = f"{artista} - {pista}"
    else:
        titulo_mostrado = e.get("title") or pista

    sub_canal = artista or e.get("channel") or e.get("uploader") or ""
    if e.get("album"):
        sub_canal = f"{sub_canal} · {e['album']}" if sub_canal else e["album"]

    return {
        "id": e["id"],
        "titulo": titulo_mostrado,
        "canal": sub_canal,
        "duracion": e.get("duration"),
        "es_cancion": filtrada_oficial or es_cancion_youtube(e),
        "url": e.get("url") or f"https://www.youtube.com/watch?v={e['id']}",
    }


def buscar_youtube(consulta, n=12):
    opts = {
        "quiet": True,
        "no_warnings": True,
        "extract_flat": True,
        "skip_download": True,
        "socket_timeout": 15,
    }
    canciones = []
    vistos = set()

    with yt_dlp.YoutubeDL(opts) as ydl:
        for busq, es_oficial in (
            (f"ytmsearch{n}:{consulta}", True),
            (f"ytsearch{n * 2}:{consulta} song", False),
            (f"ytsearch{n}:{consulta}", False),
        ):
            if len(canciones) >= n:
                break
            try:
                r = ydl.extract_info(busq, download=False)
                for e in (r or {}).get("entries") or []:
                    if not e or not e.get("id") or e["id"] in vistos:
                        continue
                    if e.get("is_live") or (e.get("duration") and e["duration"] > MAX_DURACION_CANCION):
                        continue
                    if es_oficial or es_cancion_youtube(e):
                        vistos.add(e["id"])
                        canciones.append(_formatear_entrada_cancion(e, filtrada_oficial=es_oficial))
                        if len(canciones) >= n:
                            break
            except Exception:
                pass

    return canciones[:n]


def descargar_audio(video, estado):
    CACHE.mkdir(parents=True, exist_ok=True)
    url = video.get("url") or f"https://www.youtube.com/watch?v={video['id']}"

    def hook(d):
        if estado.get("cancelado"):
            raise RuntimeError("Descarga cancelada.")
        if d.get("status") == "downloading":
            total = d.get("total_bytes") or d.get("total_bytes_estimate")
            if total:
                estado["pct"] = d.get("downloaded_bytes", 0) / total
            estado["msg"] = "Descargando el audio de YouTube..."
        elif d.get("status") == "finished":
            estado["pct"] = 1.0

    opts = {
        "format": "bestaudio/best",
        "outtmpl": str(CACHE / "%(id)s.%(ext)s"),
        "noplaylist": True,
        "quiet": True,
        "no_warnings": True,
        "noprogress": True,
        "retries": 2,
        "socket_timeout": 15,
        "progress_hooks": [hook],
    }
    with yt_dlp.YoutubeDL(opts) as ydl:
        estado["msg"] = "Buscando la canción..."
        info = ydl.extract_info(url, download=False)
        if estado.get("cancelado"):
            raise RuntimeError("Descarga cancelada.")
        if info is None:
            raise RuntimeError("No pude leer ese vídeo.")
        if info.get("entries"):
            raise RuntimeError("Eso es una lista de reproducción: pega el enlace de una canción.")
        if info.get("is_live"):
            raise RuntimeError("Las retransmisiones en directo no se pueden usar.")
        dur = info.get("duration") or 0
        if dur > MAX_DURACION:
            raise RuntimeError(f"El vídeo es demasiado largo (máximo {MAX_DURACION // 60} min).")
        estado["msg"] = "Descargando el audio de YouTube..."
        ydl.process_ie_result(info, download=True)

    vid = info["id"]
    candidatos = [
        p for p in CACHE.iterdir()
        if p.name.startswith(vid + ".")
        and p.suffix.lower() not in (".wav", ".json", ".npy", ".part")
    ]
    if not candidatos:
        raise RuntimeError("La descarga terminó pero no encuentro el archivo de audio.")
    ruta = max(candidatos, key=lambda p: p.stat().st_size)

    artista = info.get("artist") or ""
    pista = info.get("track") or info.get("title") or "Canción"
    if artista and pista.lower() not in artista.lower() and "-" not in pista:
        titulo = f"{artista} - {pista}"
    else:
        titulo = info.get("title") or pista
    canal = artista or info.get("channel") or info.get("uploader") or ""

    return vid, titulo, canal, dur, ruta


def convertir_a_wav(origen, destino):
    ff = ffmpeg_exe()
    if not ff:
        raise RuntimeError("No encuentro ffmpeg. Instálalo (https://ffmpeg.org) y vuelve a abrir el juego.")
    r = subprocess.run(
        [
            ff, "-y", "-v", "error", "-i", str(origen),
            "-vn", "-ac", "2", "-ar", "44100", "-c:a", "pcm_s16le", str(destino),
        ],
        capture_output=True,
        **_sin_ventana(),
    )
    if r.returncode != 0 or not Path(destino).exists():
        raise RuntimeError("ffmpeg no pudo convertir el audio.")


def leer_mono(wav):
    ff = ffmpeg_exe()
    if not ff:
        raise RuntimeError("No encuentro ffmpeg.")
    r = subprocess.run(
        [
            ff, "-v", "error", "-i", str(wav),
            "-f", "f32le", "-ac", "1", "-ar", str(SR), "-",
        ],
        capture_output=True,
        **_sin_ventana(),
    )
    if r.returncode != 0 or not r.stdout:
        raise RuntimeError("No pude leer el audio para analizarlo.")
    return np.frombuffer(r.stdout, dtype=np.float32)


# ════════════════════════════════════════════════════════════════════
#  ANÁLISIS DE RITMO  →  NOTAS (INCLUYENDO FLECHAS SOSTENIDAS)
# ════════════════════════════════════════════════════════════════════
def calcular_flujo(x):
    ventana = np.hanning(N_FFT).astype(np.float32)
    freqs = np.fft.rfftfreq(N_FFT, 1 / SR)
    idx = np.searchsorted(freqs, np.geomspace(50, 10000, N_BANDAS + 1))
    for i in range(1, len(idx)):
        if idx[i] <= idx[i - 1]:
            idx[i] = idx[i - 1] + 1
    if len(x) < N_FFT + HOP * 400:
        raise RuntimeError("El audio es demasiado corto.")
    vista = sliding_window_view(x, N_FFT)[::HOP]
    n = len(vista)
    energia = np.empty((n, N_BANDAS), np.float32)
    for ini in range(0, n, 2048):
        mag = np.abs(np.fft.rfft(vista[ini:ini + 2048] * ventana, axis=1))
        for b in range(N_BANDAS):
            energia[ini:ini + len(mag), b] = mag[:, idx[b]:idx[b + 1]].mean(axis=1)
    log_e = np.log1p(energia)
    return np.maximum(0, np.diff(log_e, axis=0, prepend=log_e[:1])).astype(np.float32)


def generar_notas(flujo, n_carriles, dificultad, duracion, semilla):
    cfg = DIFICULTADES[dificultad]
    rng = random.Random(semilla)
    hop_s = HOP / SR
    n = len(flujo)

    grupos = np.array_split(np.arange(N_BANDAS), n_carriles)
    carril = np.stack([flujo[:, g].sum(axis=1) for g in grupos], axis=1)

    total = np.convolve(flujo.sum(axis=1), np.ones(3) / 3, mode="same")
    w = int(1.0 / hop_s) | 1
    promedio = np.convolve(total, np.ones(w) / w, mode="same")
    fuerza = total - promedio

    maximo = sliding_window_view(np.pad(fuerza, 3, mode="edge"), 7).max(axis=1)
    frames = np.nonzero((fuerza >= maximo) & (fuerza > 0))[0]
    tiempos = (frames * HOP + N_FFT / 2) / SR
    frames = frames[(tiempos >= 1.5) & (tiempos <= duracion - 1.5)]
    if len(frames) == 0:
        return []

    por_fuerza = frames[np.argsort(-fuerza[frames])]
    objetivo = max(1, int(cfg["nps"] * max(duracion - 2.5, 1)))
    hueco = max(1, int(cfg["hueco"] / hop_s))
    bloqueado = np.zeros(n, bool)
    elegidos = []
    for f in por_fuerza:
        if bloqueado[f]:
            continue
        elegidos.append(int(f))
        bloqueado[max(0, f - hueco): f + hueco + 1] = True
        if len(elegidos) >= objetivo:
            break
    elegidos.sort()

    ref = np.percentile(carril, 95, axis=0) + 1e-6
    carril_n = carril / ref
    fuertes = np.percentile(fuerza[elegidos], 85)

    candidatas, ultimo, rep, t_acorde = [], -1, 0, -9.0
    for f in elegidos:
        puntos = carril_n[max(0, f - 1): f + 4].sum(axis=0)
        orden = [int(c) for c in np.argsort(-puntos)]
        c = orden[0]
        if n_carriles > 1:
            if c == ultimo and rep >= 2:
                c = orden[1]
            elif rng.random() < 0.2 and puntos[orden[1]] > 0.6 * puntos[orden[0]]:
                c = orden[1]
        rep = rep + 1 if c == ultimo else 0
        ultimo = c
        t = (f * HOP + N_FFT / 2) / SR
        candidatas.append({"t": t, "c": c, "dur": 0.0})
        if cfg["acordes"] and fuerza[f] >= fuertes and t - t_acorde > 0.6:
            otro = [x for x in orden if x != c][0]
            if puntos[otro] > 0.5 * puntos.max():
                candidatas.append({"t": t, "c": otro, "dur": 0.0})
                t_acorde = t

    candidatas.sort(key=lambda item: (item["t"], item["c"]))

    for idx_n, nota in enumerate(candidatas):
        if rng.random() >= HOLD_PROB:
            continue
        siguiente_t = duracion - 0.5
        for posterior in candidatas[idx_n + 1:]:
            if posterior["c"] == nota["c"]:
                siguiente_t = posterior["t"] - 0.14
                break
        max_posible = min(HOLD_MAX_DUR, siguiente_t - nota["t"])
        if max_posible >= HOLD_MIN_DUR:
            nota["dur"] = round(rng.uniform(HOLD_MIN_DUR, max_posible), 2)

    return candidatas


def preparar(video, estado, indice, aj=None):
    CACHE.mkdir(parents=True, exist_ok=True)
    vid = video.get("id")
    titulo = video.get("titulo") or "Canción"

    wav_dest = CACHE / f"{vid}.wav" if vid else None
    if not (vid and wav_dest.exists() and wav_dest.stat().st_size > 1024):
        vid, titulo, canal, dur, origen = descargar_audio(video, estado)
        if estado.get("cancelado"):
            raise RuntimeError("Descarga cancelada.")
        estado["pct"] = None
        estado["msg"] = "Convirtiendo el audio..."
        wav_dest = CACHE / f"{vid}.wav"
        convertir_a_wav(origen, wav_dest)
        try:
            origen.unlink()
        except OSError:
            pass
        indice[vid] = {"titulo": titulo, "canal": canal, "duracion": dur}
        guardar_indice(indice)
        video = {**video, "id": vid, "titulo": titulo, "canal": canal, "duracion": dur}
    else:
        titulo = indice.get(vid, {}).get("titulo", titulo)
        video = {
            **video,
            "id": vid,
            "titulo": titulo,
            "canal": indice.get(vid, {}).get("canal", video.get("canal", "")),
            "duracion": indice.get(vid, {}).get("duracion", video.get("duracion")),
        }

    if aj is not None:
        registrar_en_historial(aj, video)

    flujo_p = CACHE / f"{vid}_flujo.npy"
    if flujo_p.exists():
        flujo = np.load(flujo_p)
    else:
        estado["pct"] = None
        estado["msg"] = "Analizando el ritmo de la canción..."
        flujo = calcular_flujo(leer_mono(wav_dest))
        np.save(flujo_p, flujo)

    duracion = ((len(flujo) - 1) * HOP + N_FFT) / SR
    return {"id": vid, "titulo": titulo, "wav": wav_dest, "flujo": flujo, "duracion": duracion}


# ════════════════════════════════════════════════════════════════════
#  DIBUJO Y ESTILO APPLE
# ════════════════════════════════════════════════════════════════════
def puntos_flecha(cx, cy, tam, direccion):
    a = math.radians(ANGULO[direccion])
    c, s = math.cos(a), math.sin(a)
    r = tam / 2
    return [(cx + (x * c - y * s) * r, cy + (x * s + y * c) * r) for x, y in FLECHA]


def dibujar_flecha(surf, cx, cy, tam, direccion, color, modo="nota"):
    pts = puntos_flecha(cx, cy, tam, direccion)
    if modo == "contorno":
        pygame.draw.polygon(surf, (110, 115, 140), pts, 4)
    elif modo == "pulsada":
        pygame.draw.polygon(surf, tuple(int(v * 0.35) for v in color), pts)
        pygame.draw.polygon(surf, color, pts, 4)
    elif modo == "brillo":
        pygame.draw.polygon(surf, color, pts)
        pygame.draw.polygon(surf, (255, 255, 255), pts, 4)
    else:
        pygame.draw.polygon(surf, color, pts)
        pygame.draw.polygon(surf, tuple(int(v * 0.4) for v in color), pts, 4)


def dibujar_cola_hold(surf, cx, y_inicio, y_fin, ancho_c, color, sosteniendo=False):
    top_y = min(y_inicio, y_fin)
    bot_y = max(y_inicio, y_fin)
    alto = bot_y - top_y
    if alto <= 2:
        return
    ancho_cola = max(14, int(ancho_c * 0.24))
    rect = pygame.Rect(int(cx - ancho_cola // 2), int(top_y), int(ancho_cola), int(alto))
    col_relleno = tuple(min(255, int(v * (0.95 if sosteniendo else 0.55))) for v in color)
    col_borde = (255, 255, 255) if sosteniendo else tuple(int(v * 0.8) for v in color)
    pygame.draw.rect(surf, col_relleno, rect, border_radius=6)
    pygame.draw.rect(surf, col_borde, rect, 2, border_radius=6)


# ════════════════════════════════════════════════════════════════════
#  APLICACIÓN
# ════════════════════════════════════════════════════════════════════
class App:
    def __init__(self):
        pygame.init()
        if not pygame.mixer.get_init():
            try:
                pygame.mixer.init(44100, -16, 2, 1024)
            except pygame.error:
                pass

        CACHE.mkdir(parents=True, exist_ok=True)
        self.aj = cargar_ajustes()
        self.indice = cargar_indice()
        asegurar_audio_sistema()

        self.pantalla_completa = bool(self.aj.get("pantalla_completa", False))
        self.ancho, self.alto = ANCHO_BASE, ALTO_BASE
        self._aplicar_modo_video(guardar=False)
        pygame.display.set_caption("BeatRush · Apple Edition")
        self.reloj = pygame.time.Clock()

        fam = "sfprodisplay,sfpro,segoeui,helvetica,arial,dejavusans"
        self.f_xl = pygame.font.SysFont(fam, 76, bold=True)
        self.f_l = pygame.font.SysFont(fam, 46, bold=True)
        self.f_m = pygame.font.SysFont(fam, 28, bold=True)
        self.f_p = pygame.font.SysFont(fam, 22)
        self.f_s = pygame.font.SysFont(fam, 18)

        self.pantalla = "menu"
        self._bgm_actual = None
        self._ultimo_num_cuenta = None
        self.sfx_cuenta = None
        self.sfx_go = None
        self._cargar_sfx()

        self.sel = 0
        self.entrada = ""
        self.foco_buscar = "input"
        self.sel_historial = 0
        self.lista, self.sel_lista = [], 0
        self.titulo_lista, self.msg_lista, self.origen_lista = "", "", "menu"
        self.buscando = False
        self.estado_carga = None
        self.cancion = None
        self.modo_ctrl, self.ctrl_sel, self.escuchando = 4, 0, False
        self.preset_idx = {4: 0, 6: 0}
        self.opc_sel = 0
        self.pausado = False
        self.musica_on = False
        self.t_pausa = 0.0
        self.t0 = 0.0
        self.gano = False
        self.notas = []
        self.holds_activos = []
        self.idx_nota = 0
        self.pulsadas = []
        self.destello = []
        self.puntuacion = 0
        self.combo = 0
        self.max_combo = 0
        self.vida = 50.0
        self.suma_prec = 0.0
        self.total_juicios = 0
        self.conteo_juicios = {}
        self.fallos = 0
        self.juicio_actual = None
        self.juicio_timer = 0.0
        self.juicio_dur = 0.55
        self.juicio_pulso = 0

        self.sincronizar_bgm()

    def _cargar_sfx(self):
        if not pygame.mixer.get_init():
            return
        asegurar_audio_sistema()
        try:
            if SFX_CUENTA_PATH.exists():
                self.sfx_cuenta = pygame.mixer.Sound(str(SFX_CUENTA_PATH))
            if SFX_GO_PATH.exists():
                self.sfx_go = pygame.mixer.Sound(str(SFX_GO_PATH))
        except pygame.error:
            pass

    def _reproducir_sfx_cuenta(self, num):
        vol = max(0.0, min(1.0, float(self.aj.get("volumen", 0.8))))
        snd = self.sfx_go if num == 1 else self.sfx_cuenta
        if snd is not None:
            try:
                snd.set_volume(vol)
                snd.play()
            except pygame.error:
                pass

    def _bgm_deseada(self):
        if self.pantalla == "jugando":
            return None
        if self.pantalla == "cargando":
            return "carga"
        return "menu"

    def sincronizar_bgm(self, forzar=False):
        if not pygame.mixer.get_init():
            return
        deseada = self._bgm_deseada()
        vol_bgm = round(self.aj["volumen"] * 0.65, 3)

        if deseada is None:
            if self._bgm_actual is not None:
                try:
                    pygame.mixer.music.stop()
                except pygame.error:
                    pass
                self._bgm_actual = None
            return

        if deseada != self._bgm_actual or forzar:
            ruta = BGM_CARGA_PATH if deseada == "carga" else BGM_MENU_PATH
            if not ruta.exists():
                asegurar_audio_sistema()
            try:
                pygame.mixer.music.stop()
                pygame.mixer.music.load(str(ruta))
                pygame.mixer.music.set_volume(vol_bgm)
                pygame.mixer.music.play(loops=-1)
                self._bgm_actual = deseada
            except pygame.error:
                pass
        else:
            try:
                pygame.mixer.music.set_volume(vol_bgm)
                if not pygame.mixer.music.get_busy():
                    pygame.mixer.music.play(loops=-1)
            except pygame.error:
                pass

    def _aplicar_modo_video(self, guardar=True):
        if self.pantalla_completa:
            try:
                self.pant = pygame.display.set_mode((0, 0), pygame.FULLSCREEN)
            except pygame.error:
                self.pant = pygame.display.set_mode((ANCHO_BASE, ALTO_BASE), pygame.RESIZABLE)
        else:
            try:
                self.pant = pygame.display.set_mode((ANCHO_BASE, ALTO_BASE), pygame.RESIZABLE)
            except pygame.error:
                self.pant = pygame.display.set_mode((ANCHO_BASE, ALTO_BASE))
        self.ancho, self.alto = self.pant.get_size()
        if guardar:
            self.aj["pantalla_completa"] = self.pantalla_completa
            guardar_ajustes(self.aj)

    def alternar_pantalla_completa(self):
        self.pantalla_completa = not self.pantalla_completa
        self._aplicar_modo_video(guardar=True)

    # ───────────── helpers de UI estilo Apple ─────────────
    def texto(self, s, fuente, color, pos, ancla="centro", alpha=None):
        img = fuente.render(str(s), True, color)
        r = img.get_rect()
        setattr(r, {"centro": "center", "izq": "midleft", "der": "midright"}[ancla], pos)
        if alpha is not None:
            img.set_alpha(alpha)
        self.pant.blit(img, r)
        return r

    def tarjeta(self, rect, activa=False, borde_color=None, radio=16):
        fondo = SUPERFICIE_SEL if activa else SUPERFICIE
        pygame.draw.rect(self.pant, fondo, rect, border_radius=radio)
        borde = borde_color or (ACENTO_APPLE if activa else BORDE_SUTIL)
        pygame.draw.rect(self.pant, borde, rect, 2 if activa else 1, border_radius=radio)

    def pill(self, texto_pill, pos, color_fondo=(34, 37, 52), color_texto=BLANCO, ancla="der"):
        img = self.f_s.render(texto_pill, True, color_texto)
        pad_x, pad_y = 12, 5
        rect = pygame.Rect(0, 0, img.get_width() + pad_x * 2, img.get_height() + pad_y * 2)
        setattr(rect, {"centro": "center", "izq": "midleft", "der": "midright"}[ancla], pos)
        pygame.draw.rect(self.pant, color_fondo, rect, border_radius=999)
        self.pant.blit(img, img.get_rect(center=rect.center))
        return rect

    def fondo_apple(self):
        w, h = self.ancho, self.alto
        p = self.pant
        p.fill(BG)
        n_barras = 32
        ancho_total = max(200, w - 120)
        paso = ancho_total / n_barras
        ahora = time.time()
        for b in range(n_barras):
            onda = 0.5 + 0.5 * math.sin(ahora * 2.4 + b * 0.45) * math.cos(ahora * 1.1 - b * 0.2)
            alto = max(4, int(10 + onda * 26))
            x = int(60 + b * paso + paso * 0.25)
            w_b = max(4, int(paso * 0.5))
            rect_b = pygame.Rect(x, h - 14 - alto, w_b, alto)
            pygame.draw.rect(p, (24, 27, 40), rect_b, border_radius=999)

    def titulo(self, s, sub=None):
        cx = self.ancho // 2
        self.pill("BEATRUSH · CANCIONES", (cx, 34), (38, 16, 24), ACENTO_ROSA, "centro")
        self.texto(s, self.f_l, BLANCO, (cx, 78))
        if sub:
            self.texto(sub, self.f_p, GRIS, (cx, 118))

    def ejecutar(self):
        while True:
            dt = min(self.reloj.tick(FPS) / 1000.0, 0.1)
            for ev in pygame.event.get():
                if ev.type == pygame.QUIT:
                    self.salir()
                elif ev.type == pygame.VIDEORESIZE and not self.pantalla_completa:
                    self.pant = pygame.display.set_mode(
                        (max(800, ev.w), max(600, ev.h)), pygame.RESIZABLE
                    )
                    self.ancho, self.alto = self.pant.get_size()
                elif ev.type == pygame.KEYDOWN and (
                    ev.key == pygame.K_F11
                    or (ev.key == pygame.K_RETURN and ev.mod & pygame.KMOD_ALT)
                ):
                    self.alternar_pantalla_completa()
                    continue
                if (
                    ev.type == getattr(pygame, "WINDOWFOCUSLOST", -1)
                    and self.pantalla == "jugando"
                    and not self.pausado
                ):
                    self.pausar()
                manejador = getattr(self, f"ev_{self.pantalla}", None)
                if manejador:
                    manejador(ev)
            self.sincronizar_bgm()
            upd = getattr(self, f"upd_{self.pantalla}", None)
            if upd:
                upd(dt)
            dib = getattr(self, f"dib_{self.pantalla}", None)
            if dib:
                dib()
            pygame.display.flip()

    def salir(self):
        if self.estado_carga:
            self.estado_carga["cancelado"] = True
        guardar_ajustes(self.aj)
        try:
            pygame.mixer.music.stop()
        except Exception:
            pass
        pygame.quit()
        sys.exit()

    # ───────────── MENÚ ─────────────
    def ev_menu(self, ev):
        if ev.type != pygame.KEYDOWN:
            return
        k = ev.key
        if k == pygame.K_UP:
            self.sel = (self.sel - 1) % 7
        elif k == pygame.K_DOWN:
            self.sel = (self.sel + 1) % 7
        elif k in (pygame.K_LEFT, pygame.K_RIGHT):
            d = 1 if k == pygame.K_RIGHT else -1
            if self.sel == 2:
                i = NOMBRES_DIF.index(self.aj["dificultad"])
                self.aj["dificultad"] = NOMBRES_DIF[(i + d) % len(NOMBRES_DIF)]
                guardar_ajustes(self.aj)
            elif self.sel == 3:
                self.aj["modo"] = 6 if self.aj["modo"] == 4 else 4
                guardar_ajustes(self.aj)
        elif k in (pygame.K_RETURN, pygame.K_KP_ENTER):
            if self.sel == 0:
                self.entrada = ""
                self.foco_buscar = "input"
                self.sel_historial = 0
                pygame.key.start_text_input()
                self.pantalla = "buscar"
            elif self.sel == 1:
                self.abrir_guardadas()
            elif self.sel == 2:
                i = NOMBRES_DIF.index(self.aj["dificultad"])
                self.aj["dificultad"] = NOMBRES_DIF[(i + 1) % len(NOMBRES_DIF)]
                guardar_ajustes(self.aj)
            elif self.sel == 3:
                self.aj["modo"] = 6 if self.aj["modo"] == 4 else 4
                guardar_ajustes(self.aj)
            elif self.sel == 4:
                self.modo_ctrl, self.ctrl_sel, self.escuchando = self.aj["modo"], 0, False
                self.pantalla = "controles"
            elif self.sel == 5:
                self.opc_sel = 0
                self.pantalla = "opciones"
            elif self.sel == 6:
                self.salir()

    def dib_menu(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        p = self.pant
        self.fondo_apple()
        self.pill("FAN - MADE", (cx, 42), (42, 16, 25), ACENTO_ROSA, "centro")
        self.texto("BeatRush", self.f_xl, BLANCO, (cx, 98))
        self.texto("juego hecho con amor :3", self.f_p, GRIS, (cx, 152))

        items = [
            ("Buscar o pegar canción de YouTube", "Acción"),
            ("Canciones descargadas", "Sin conexión"),
            (f"Dificultad:  {self.aj['dificultad']}", "◀  ▶"),
            (f"Disposición:  {self.aj['modo']} Teclas", "◀  ▶"),
            ("Controles y presets", "Configurar"),
            ("Opciones y sincronía", "Ajustar"),
            ("Salir", "Cerrar"),
        ]
        ancho_fila = min(720, w - 120)
        for i, (label, tag) in enumerate(items):
            y = 224 + i * 60
            rect = pygame.Rect(cx - ancho_fila // 2, y - 24, ancho_fila, 48)
            activa = (i == self.sel)
            self.tarjeta(rect, activa=activa, radio=14)
            if activa:
                pygame.draw.rect(p, ACENTO_APPLE, (rect.x, rect.y + 10, 5, rect.h - 20), border_radius=4)
            self.texto(label, self.f_p, BLANCO if activa else GRIS, (rect.x + 26, rect.centery), "izq")
            self.pill(
                tag,
                (rect.right - 18, rect.centery),
                (52, 18, 28) if activa else (30, 33, 46),
                ACENTO_ROSA if activa else GRIS,
                "der",
            )

        self.texto(
            "↑ / ↓ Navegar   ·   ← / → Cambiar   ·   F11 Pantalla completa   ·   Enter Seleccionar",
            self.f_s,
            GRIS,
            (cx, h - 26),
        )

    # ───────────── BUSCAR (CON HISTORIAL Y BORRADO) ─────────────
    def ev_buscar(self, ev):
        historial = self.aj.get("historial_canciones") or []
        if ev.type == pygame.TEXTINPUT and self.foco_buscar == "input":
            self.entrada = (self.entrada + ev.text)[:200]
        elif ev.type == pygame.KEYDOWN:
            if ev.key == pygame.K_ESCAPE:
                pygame.key.stop_text_input()
                self.pantalla = "menu"
            elif ev.key == pygame.K_TAB and historial:
                if self.foco_buscar == "input":
                    self.foco_buscar = "historial"
                    pygame.key.stop_text_input()
                else:
                    self.foco_buscar = "input"
                    pygame.key.start_text_input()
            elif ev.key == pygame.K_DOWN and historial:
                if self.foco_buscar != "historial":
                    self.foco_buscar = "historial"
                    self.sel_historial = 0
                    pygame.key.stop_text_input()
                else:
                    self.sel_historial = (self.sel_historial + 1) % len(historial)
            elif ev.key == pygame.K_UP and historial and self.foco_buscar == "historial":
                if self.sel_historial == 0:
                    self.foco_buscar = "input"
                    pygame.key.start_text_input()
                else:
                    self.sel_historial = (self.sel_historial - 1) % len(historial)
            elif ev.key in (pygame.K_DELETE, pygame.K_BACKSPACE) and self.foco_buscar == "historial" and historial:
                actual = eliminar_de_historial(self.aj, self.sel_historial)
                if not actual:
                    self.sel_historial = 0
                    self.foco_buscar = "input"
                    pygame.key.start_text_input()
                else:
                    self.sel_historial = min(self.sel_historial, len(actual) - 1)
            elif ev.key == pygame.K_BACKSPACE and self.foco_buscar == "input":
                self.entrada = self.entrada[:-1]
            elif ev.key == pygame.K_v and ev.mod & (pygame.KMOD_CTRL | pygame.KMOD_META):
                pegado = portapapeles().strip().splitlines()
                if pegado:
                    self.foco_buscar = "input"
                    pygame.key.start_text_input()
                    self.entrada = (self.entrada + pegado[0].strip())[:200]
            elif ev.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                if self.foco_buscar == "historial" and historial:
                    elegida = historial[self.sel_historial % len(historial)]
                    registrar_en_historial(self.aj, elegida)
                    self.iniciar_carga(elegida)
                else:
                    self.enviar_busqueda()

    def enviar_busqueda(self):
        q = self.entrada.strip()
        if not q:
            return
        pygame.key.stop_text_input()
        vid = extraer_id(q)
        if vid or q.startswith("http"):
            titulo = self.indice.get(vid, {}).get("titulo", "Canción de YouTube") if vid else "Canción"
            video = {"id": vid, "url": q, "titulo": titulo, "es_cancion": True}
            registrar_en_historial(self.aj, video)
            self.iniciar_carga(video)
            return
        self.lista, self.sel_lista, self.msg_lista = [], 0, ""
        self.titulo_lista = f'Canciones para "{q}"'
        self.origen_lista = "buscar"
        self.buscando = True
        self.pantalla = "resultados"
        threading.Thread(target=self._hilo_busqueda, args=(q,), daemon=True).start()

    def _hilo_busqueda(self, q):
        try:
            res = buscar_youtube(q)
            self.lista = res
            self.msg_lista = "" if res else "No encontré canciones claras para esa búsqueda. Prueba con artista y título."
        except Exception as e:
            self.msg_lista = "Error al buscar: " + limpiar_error(e)
        self.buscando = False

    def dib_buscar(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        p = self.pant
        self.fondo_apple()
        historial = self.aj.get("historial_canciones") or []
        self.titulo(
            "Buscar canción",
            "Escribe artista y canción, pega un enlace (Ctrl+V) o elige una búsqueda reciente",
        )
        margen = max(80, min(160, w // 8))
        ancho_panel = w - margen * 2
        caja = pygame.Rect(margen, 168, ancho_panel, 66)
        foco_input = (self.foco_buscar == "input")
        self.tarjeta(caja, activa=foco_input, borde_color=ACENTO_APPLE if foco_input else BORDE_SUTIL, radio=16)
        s = self.entrada
        while s and self.f_m.size(s)[0] > caja.w - 60:
            s = s[1:]
        r = self.texto(s, self.f_m, BLANCO, (caja.x + 22, caja.centery), "izq")
        if foco_input and int(time.time() * 2) % 2 == 0:
            pygame.draw.rect(p, ACENTO_APPLE, (r.right + 4, caja.y + 16, 3, caja.h - 32), border_radius=2)
        if not self.entrada:
            self.texto(
                "Ej: CG5 - Good To Be Alive o Ironmouse",
                self.f_p,
                GRIS,
                (caja.x + 22, caja.centery + 1),
                "izq",
            )

        self.texto("Últimas canciones buscadas", self.f_p, BLANCO, (margen, 268), "izq")
        if historial:
            self.pill(f"{len(historial)} recientes", (w - margen, 268), (34, 37, 52), GRIS, "der")
            max_vis = max(3, min(5, (h - 360) // 66))
            for idx_h, item in enumerate(historial[:max_vis]):
                y = 314 + idx_h * 66
                rect_h = pygame.Rect(margen, y - 26, ancho_panel, 56)
                activa_h = (self.foco_buscar == "historial" and idx_h == self.sel_historial)
                self.tarjeta(rect_h, activa=activa_h, radio=14)
                self.texto(
                    ajustar(self.f_p, item.get("titulo", "Canción"), max(180, ancho_panel - 320)),
                    self.f_p,
                    BLANCO if activa_h else (215, 218, 232),
                    (rect_h.x + 20, y - 9),
                    "izq",
                )
                sub = item.get("canal") or "YouTube"
                self.texto(
                    ajustar(self.f_s, sub, max(180, ancho_panel - 320)),
                    self.f_s,
                    GRIS,
                    (rect_h.x + 20, y + 13),
                    "izq",
                )
                self.pill("♪ Reciente", (rect_h.right - 98, y), (48, 17, 27), ACENTO_ROSA, "der")
                self.pill(fmt_dur(item.get("duracion")), (rect_h.right - 18, y), (28, 31, 44), GRIS, "der")
        else:
            vacio = pygame.Rect(margen, 298, ancho_panel, 90)
            self.tarjeta(vacio, activa=False, radio=14)
            self.texto(
                "Aún no hay canciones recientes. Busca o pega un enlace para guardarlas aquí.",
                self.f_s,
                GRIS,
                vacio.center,
            )

        self.texto(
            "Enter Jugar/Buscar   ·   Supr Borrar reciente   ·   Tab Foco   ·   Esc Volver",
            self.f_s,
            GRIS,
            (cx, h - 26),
        )

    # ───────────── LISTAS ─────────────
    def abrir_guardadas(self):
        guardadas = []
        for vid, d in self.indice.items():
            wav_p = CACHE / f"{vid}.wav"
            if wav_p.exists() and wav_p.stat().st_size > 1024:
                guardadas.append({
                    "id": vid,
                    "titulo": d.get("titulo", vid),
                    "canal": d.get("canal", ""),
                    "duracion": d.get("duracion"),
                    "es_cancion": True,
                })
        self.lista, self.sel_lista = guardadas, 0
        self.titulo_lista = "Biblioteca descargada"
        self.msg_lista = "" if guardadas else "Aún no has descargado ninguna canción."
        self.origen_lista, self.buscando = "menu", False
        self.pantalla = "resultados"

    def ev_resultados(self, ev):
        if ev.type != pygame.KEYDOWN:
            return
        if ev.key == pygame.K_ESCAPE:
            if self.origen_lista == "buscar":
                self.foco_buscar = "input"
                pygame.key.start_text_input()
            self.pantalla = self.origen_lista
        elif self.lista and ev.key == pygame.K_UP:
            self.sel_lista = (self.sel_lista - 1) % len(self.lista)
        elif self.lista and ev.key == pygame.K_DOWN:
            self.sel_lista = (self.sel_lista + 1) % len(self.lista)
        elif self.lista and ev.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            elegida = self.lista[self.sel_lista]
            registrar_en_historial(self.aj, elegida)
            self.iniciar_carga(elegida)

    def dib_resultados(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        self.fondo_apple()
        self.titulo(ajustar(self.f_l, self.titulo_lista, w - 140), "Filtrado para priorizar canciones de YouTube")
        if self.buscando:
            puntos = "." * (int(time.time() * 3) % 4)
            self.texto("Buscando canciones en YouTube" + puntos, self.f_m, BLANCO, (cx, h // 2))
        elif not self.lista:
            for i, l in enumerate(partir(self.f_p, self.msg_lista, w - 220)):
                self.texto(l, self.f_p, ACENTO_ROSA, (cx, h // 2 + i * 30))
        else:
            margen = max(70, min(110, w // 10))
            ancho_fila = w - margen * 2
            visibles = max(5, min(9, (h - 220) // 68))
            ini = max(0, min(self.sel_lista - visibles // 2, len(self.lista) - visibles))
            for j, v in enumerate(self.lista[ini:ini + visibles]):
                i = ini + j
                y = 172 + j * 68
                rect = pygame.Rect(margen, y - 28, ancho_fila, 58)
                activa = (i == self.sel_lista)
                self.tarjeta(rect, activa=activa, radio=14)
                self.texto(
                    ajustar(self.f_p, v["titulo"], max(200, ancho_fila - 280)),
                    self.f_p,
                    BLANCO if activa else (210, 212, 225),
                    (rect.x + 22, y - 10),
                    "izq",
                )
                self.texto(
                    ajustar(self.f_s, v.get("canal", "") or "YouTube", max(200, ancho_fila - 280)),
                    self.f_s,
                    GRIS,
                    (rect.x + 22, y + 14),
                    "izq",
                )
                if v.get("es_cancion"):
                    self.pill("♪ Canción", (rect.right - 105, y), (48, 17, 27), ACENTO_ROSA, "der")
                self.pill(fmt_dur(v.get("duracion")), (rect.right - 18, y), (28, 31, 44), GRIS, "der")
        self.texto("↑ / ↓ Elegir   ·   Enter Jugar   ·   Esc Volver", self.f_s, GRIS, (cx, h - 26))

    # ───────────── CARGA ─────────────
    def iniciar_carga(self, video):
        pygame.key.stop_text_input()
        if self.estado_carga:
            self.estado_carga["cancelado"] = True
        est = {
            "msg": "Preparando...",
            "pct": None,
            "listo": False,
            "error": None,
            "cancion": None,
            "cancelado": False,
        }
        self.estado_carga = est
        self.pantalla = "cargando"
        self.sincronizar_bgm()
        threading.Thread(target=self._hilo_carga, args=(video, est), daemon=True).start()

    def _hilo_carga(self, video, est):
        try:
            cancion = preparar(video, est, self.indice, self.aj)
            if not est.get("cancelado"):
                est["cancion"] = cancion
        except Exception as e:
            if not est.get("cancelado"):
                est["error"] = limpiar_error(e)
        est["listo"] = True

    def mostrar_error(self, msg):
        self.estado_carga = {
            "msg": "",
            "pct": None,
            "listo": True,
            "error": msg,
            "cancion": None,
            "cancelado": False,
        }
        self.pantalla = "cargando"
        self.sincronizar_bgm()

    def ev_cargando(self, ev):
        if ev.type == pygame.KEYDOWN and ev.key == pygame.K_ESCAPE:
            if self.estado_carga:
                self.estado_carga["cancelado"] = True
            self.estado_carga = None
            self.pantalla = "menu"
            self.sincronizar_bgm()

    def upd_cargando(self, dt):
        e = self.estado_carga
        if e and not e.get("cancelado") and e["listo"] and not e["error"] and e["cancion"]:
            cancion = e["cancion"]
            self.estado_carga = None
            self.empezar(cancion)

    def dib_cargando(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        p = self.pant
        self.fondo_apple()
        e = self.estado_carga or {"msg": "", "pct": None, "error": None}
        if e.get("error"):
            self.texto("No se pudo cargar la canción", self.f_l, ACENTO_ROSA, (cx, 195))
            for i, l in enumerate(partir(self.f_p, e["error"], w - 240)):
                self.texto(l, self.f_p, BLANCO, (cx, 290 + i * 32))
            self.texto(
                "Consejo: mantén actualizado yt-dlp con  pip install -U yt-dlp",
                self.f_s,
                GRIS,
                (cx, h - 76),
            )
            self.texto("Esc Volver al menú", self.f_s, GRIS, (cx, h - 26))
        else:
            card = pygame.Rect(cx - 340, 220, 680, 230)
            self.tarjeta(card, activa=True, borde_color=BORDE_SUTIL, radio=18)
            puntos = "." * (int(time.time() * 3) % 4)
            self.texto((e.get("msg") or "Cargando") + puntos, self.f_m, BLANCO, (cx, 285))
            if e.get("pct") is not None:
                pct = max(0.0, min(1.0, float(e["pct"])))
                barra = pygame.Rect(cx - 240, 345, 480, 16)
                pygame.draw.rect(p, (36, 39, 54), barra, border_radius=999)
                if pct > 0:
                    pygame.draw.rect(
                        p,
                        ACENTO_APPLE,
                        (barra.x, barra.y, max(16, int(barra.w * pct)), barra.h),
                        border_radius=999,
                    )
                self.texto(f"{int(pct * 100)} %", self.f_p, ACENTO_ROSA, (cx, 395))
            self.texto("Esc Cancelar y volver al menú", self.f_s, GRIS, (cx, h - 26))

    # ───────────── CONTROLES ─────────────
    def ev_controles(self, ev):
        if ev.type != pygame.KEYDOWN:
            return
        if self.escuchando:
            if ev.key != pygame.K_ESCAPE:
                self.aj["teclas"][str(self.modo_ctrl)][self.ctrl_sel] = ev.key
                guardar_ajustes(self.aj)
            self.escuchando = False
            return

        if ev.key == pygame.K_ESCAPE:
            self.pantalla = "menu"
        elif ev.key == pygame.K_TAB:
            self.modo_ctrl = 6 if self.modo_ctrl == 4 else 4
            self.ctrl_sel = min(self.ctrl_sel, self.modo_ctrl - 1)
        elif ev.key == pygame.K_UP:
            self.ctrl_sel = (self.ctrl_sel - 1) % self.modo_ctrl
        elif ev.key == pygame.K_DOWN:
            self.ctrl_sel = (self.ctrl_sel + 1) % self.modo_ctrl
        elif ev.key in (pygame.K_LEFT, pygame.K_RIGHT):
            presets = PRESETS[self.modo_ctrl]
            idx = (self.preset_idx[self.modo_ctrl] + (1 if ev.key == pygame.K_RIGHT else -1)) % len(presets)
            self.preset_idx[self.modo_ctrl] = idx
            self.aj["teclas"][str(self.modo_ctrl)] = list(presets[idx][1])
            guardar_ajustes(self.aj)
        elif ev.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            self.escuchando = True
        elif ev.key in (pygame.K_BACKSPACE, pygame.K_DELETE):
            presets = PRESETS[self.modo_ctrl]
            self.aj["teclas"][str(self.modo_ctrl)] = list(presets[0][1])
            self.preset_idx[self.modo_ctrl] = 0
            guardar_ajustes(self.aj)

    def dib_controles(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        self.fondo_apple()
        self.titulo(
            f"Controles · {self.modo_ctrl} Teclas",
            "Tab 4K/6K   ·   ←/→ Preset   ·   Enter Reasignar   ·   Retroceso Reset",
        )
        teclas = self.aj["teclas"][str(self.modo_ctrl)]
        carriles = CARRILES[self.modo_ctrl]
        ancho_fila = min(600, w - 120)
        for i, (direc, col) in enumerate(carriles):
            y = 188 + i * 68
            sel = (i == self.ctrl_sel)
            rect = pygame.Rect(cx - ancho_fila // 2, y - 25, ancho_fila, 52)
            self.tarjeta(rect, activa=sel, borde_color=col if sel else BORDE_SUTIL, radio=14)
            self.texto(f"Carril {i + 1} · {direc}", self.f_p, col, (rect.x + 22, y), "izq")
            etiqueta = "PULSA UNA TECLA..." if (sel and self.escuchando) else pygame.key.name(teclas[i]).upper()
            self.pill(
                etiqueta,
                (rect.right - 18, y),
                (55, 20, 32) if sel else (32, 35, 48),
                AMARILLO if sel else BLANCO,
                "der",
            )
        self.texto("Esc Volver al menú", self.f_s, GRIS, (cx, h - 26))

    # ───────────── OPCIONES ─────────────
    def _items_opciones(self):
        return [
            ("pantalla_completa", f"Pantalla completa:  {'Activada (F11)' if self.pantalla_completa else 'Ventana (F11)'}"),
            ("velocidad", f"Velocidad de caída:  {self.aj['velocidad']}"),
            ("volumen", f"Volumen:  {int(round(self.aj['volumen'] * 100))} %"),
            ("offset_ms", f"Sincronía / Offset:  {self.aj['offset_ms']} ms"),
            ("ghost", f"Ghost tapping:  {'Activado' if self.aj['ghost'] else 'Desactivado'}"),
        ]

    def ev_opciones(self, ev):
        if ev.type != pygame.KEYDOWN:
            return
        items = self._items_opciones()
        if ev.key == pygame.K_ESCAPE:
            self.pantalla = "menu"
        elif ev.key == pygame.K_UP:
            self.opc_sel = (self.opc_sel - 1) % len(items)
        elif ev.key == pygame.K_DOWN:
            self.opc_sel = (self.opc_sel + 1) % len(items)
        elif ev.key in (pygame.K_LEFT, pygame.K_RIGHT, pygame.K_RETURN, pygame.K_KP_ENTER):
            d = -1 if ev.key == pygame.K_LEFT else 1
            clave = items[self.opc_sel][0]
            if clave == "pantalla_completa":
                self.alternar_pantalla_completa()
            elif clave == "velocidad":
                self.aj["velocidad"] = max(1, min(10, self.aj["velocidad"] + d))
                guardar_ajustes(self.aj)
            elif clave == "volumen":
                self.aj["volumen"] = max(0.0, min(1.0, round(self.aj["volumen"] + d * 0.05, 2)))
                guardar_ajustes(self.aj)
                self.sincronizar_bgm()
            elif clave == "offset_ms":
                self.aj["offset_ms"] = max(-300, min(300, self.aj["offset_ms"] + d * 10))
                guardar_ajustes(self.aj)
            elif clave == "ghost":
                self.aj["ghost"] = not self.aj["ghost"]
                guardar_ajustes(self.aj)

    def dib_opciones(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        self.fondo_apple()
        self.titulo("Opciones", "Ajusta pantalla, caída de flechas, volumen y sincronía")
        items = self._items_opciones()
        ancho_fila = min(720, w - 120)
        for i, (_, texto_item) in enumerate(items):
            y = 212 + i * 68
            rect = pygame.Rect(cx - ancho_fila // 2, y - 26, ancho_fila, 52)
            activa = (i == self.opc_sel)
            self.tarjeta(rect, activa=activa, radio=14)
            self.texto(texto_item, self.f_p, BLANCO if activa else GRIS, (rect.x + 24, y), "izq")
            self.pill("◀  ▶", (rect.right - 18, y), (48, 17, 27) if activa else (30, 33, 46), ACENTO_ROSA if activa else GRIS, "der")
        self.texto(
            "↑ / ↓ Seleccionar   ·   ← / → Ajustar   ·   F11 Pantalla completa   ·   Esc Volver",
            self.f_s,
            GRIS,
            (cx, h - 26),
        )

    # ───────────── PARTIDA ─────────────
    def empezar(self, cancion):
        self.cancion = cancion
        n_carriles = self.aj["modo"]
        semilla = zlib.crc32(f"{cancion['id']}:{n_carriles}:{self.aj['dificultad']}".encode()) & 0xFFFFFFFF
        self.notas = generar_notas(
            cancion["flujo"], n_carriles, self.aj["dificultad"], cancion["duracion"], semilla
        )
        self.holds_activos = []
        self.idx_nota = 0
        self.pulsadas = [False] * n_carriles
        self.destello = [0.0] * n_carriles
        self.puntuacion = 0
        self.combo = 0
        self.max_combo = 0
        self.vida = 50.0
        self.suma_prec = 0.0
        self.total_juicios = 0
        self.conteo_juicios = {nombre: 0 for nombre, *_ in JUICIOS}
        self.fallos = 0
        self.juicio_actual = None
        self.juicio_timer = 0.0
        self.juicio_dur = 0.55
        self.juicio_pulso = 0
        self.pausado = False
        self.musica_on = False
        self._ultimo_num_cuenta = None
        self.t_pausa = 0.0
        self.t0 = time.perf_counter()
        self.gano = False
        try:
            pygame.mixer.music.stop()
            self._bgm_actual = None
            pygame.mixer.music.load(str(cancion["wav"]))
            pygame.mixer.music.set_volume(self.aj["volumen"])
        except pygame.error as e:
            self.mostrar_error(f"No se pudo cargar el audio en el mezclador: {e}")
            return
        self.pantalla = "jugando"

    def pausar(self):
        if self.pausado:
            return
        self.pausado = True
        self.t_pausa = time.perf_counter()
        if self.musica_on:
            try:
                pygame.mixer.music.pause()
            except pygame.error:
                pass

    def reanudar(self):
        if not self.pausado:
            return
        self.t0 += time.perf_counter() - self.t_pausa
        self.pausado = False
        if self.musica_on:
            try:
                pygame.mixer.music.unpause()
            except pygame.error:
                pass

    def _tiempo_cancion(self):
        if self.pausado:
            return (self.t_pausa - self.t0) - LEAD_IN
        return (time.perf_counter() - self.t0) - LEAD_IN

    def _activar_juicio_balatro(self, nombre, col):
        self.juicio_actual = (nombre, col)
        self.juicio_dur = 0.62
        self.juicio_timer = self.juicio_dur
        self.juicio_pulso = 1 if self.juicio_pulso == 0 else -1

    def _registrar_juicio(self, nombre, puntos, dvida, prec):
        self.puntuacion += puntos
        self.combo += 1
        self.max_combo = max(self.max_combo, self.combo)
        self.vida = max(0.0, min(100.0, self.vida + dvida))
        self.suma_prec += prec
        self.total_juicios += 1
        self.conteo_juicios[nombre] = self.conteo_juicios.get(nombre, 0) + 1
        col = next(c for n, *_, c in JUICIOS if n == nombre)
        self._activar_juicio_balatro(nombre, col)

    def _registrar_fallo(self, contar_nota=True, mostrar_miss=True):
        if contar_nota:
            self.combo = 0
            self.fallos += 1
            self.suma_prec += 0.0
            self.total_juicios += 1
        dano = DIFICULTADES[self.aj["dificultad"]]["dano"]
        self.vida = max(0.0, min(100.0, self.vida - dano))
        if contar_nota and mostrar_miss:
            self._activar_juicio_balatro("MISS", ACENTO_APPLE)

    def _soltar_carril(self, c, t_obj):
        self.pulsadas[c] = False
        for h in self.holds_activos:
            if h["c"] == c and h["sosteniendo"]:
                h["sosteniendo"] = False
                if h["t_fin"] - t_obj > HOLD_GRACE_S:
                    self._registrar_fallo(contar_nota=False, mostrar_miss=False)
                else:
                    h["completado"] = True

    def ev_jugando(self, ev):
        if ev.type == pygame.KEYDOWN and ev.key == pygame.K_ESCAPE:
            if self.pausado:
                self.reanudar()
            else:
                self.pausar()
            return

        if self.pausado:
            if ev.type == pygame.KEYDOWN:
                if ev.key in (pygame.K_RETURN, pygame.K_SPACE):
                    self.reanudar()
                elif ev.key == pygame.K_r:
                    try:
                        pygame.mixer.music.stop()
                    except pygame.error:
                        pass
                    self.empezar(self.cancion)
                elif ev.key == pygame.K_BACKSPACE:
                    try:
                        pygame.mixer.music.stop()
                    except pygame.error:
                        pass
                    self._bgm_actual = None
                    self.pantalla = "menu"
                    self.sincronizar_bgm()
            return

        n_carriles = self.aj["modo"]
        teclas = self.aj["teclas"][str(n_carriles)]
        if ev.type == pygame.KEYDOWN and ev.key in teclas:
            c = teclas.index(ev.key)
            self.pulsadas[c] = True
            self.destello[c] = 0.12
            t_obj = self._tiempo_cancion() + (self.aj["offset_ms"] / 1000.0)

            mejor_idx = None
            mejor_dt = VENTANA_MAX + 1.0
            for i in range(self.idx_nota, len(self.notas)):
                nota = self.notas[i]
                if nota["t"] - t_obj > VENTANA_MAX:
                    break
                if nota["c"] == c:
                    dt = abs(nota["t"] - t_obj)
                    if dt <= VENTANA_MAX and dt < mejor_dt:
                        mejor_dt = dt
                        mejor_idx = i

            if mejor_idx is not None:
                nota = self.notas.pop(mejor_idx)
                for nombre, vent, pts, dvida, prec, _ in JUICIOS:
                    if mejor_dt <= vent:
                        self._registrar_juicio(nombre, pts, dvida, prec)
                        break
                if nota["dur"] > 0:
                    self.holds_activos.append({
                        "c": c,
                        "t_fin": nota["t"] + nota["dur"],
                        "sosteniendo": True,
                        "completado": False,
                        "acc_tick": 0.0,
                    })
            elif not self.aj["ghost"]:
                self._registrar_fallo(contar_nota=False)

        elif ev.type == pygame.KEYUP and ev.key in teclas:
            c = teclas.index(ev.key)
            t_obj = self._tiempo_cancion() + (self.aj["offset_ms"] / 1000.0)
            self._soltar_carril(c, t_obj)

    def upd_jugando(self, dt):
        if self.pausado:
            return
        for i in range(len(self.destello)):
            if self.destello[i] > 0:
                self.destello[i] = max(0.0, self.destello[i] - dt)

        if self.juicio_timer > 0:
            self.juicio_timer = max(0.0, self.juicio_timer - dt)
            if self.juicio_timer == 0:
                self.juicio_actual = None

        t_c = self._tiempo_cancion()
        if t_c < 0.0:
            num_actual = max(1, math.ceil(-t_c))
            if num_actual != self._ultimo_num_cuenta:
                self._ultimo_num_cuenta = num_actual
                self._reproducir_sfx_cuenta(num_actual)
        else:
            self._ultimo_num_cuenta = None

        if not self.musica_on and t_c >= 0.0:
            try:
                pygame.mixer.music.play()
                self.musica_on = True
            except pygame.error:
                self.musica_on = True

        t_obj = t_c + (self.aj["offset_ms"] / 1000.0)
        while self.idx_nota < len(self.notas) and self.notas[self.idx_nota]["t"] < t_obj - VENTANA_MAX:
            nota = self.notas[self.idx_nota]
            self.idx_nota += 1
            self._registrar_fallo(contar_nota=True)
            if nota["dur"] > 0:
                self.holds_activos.append({
                    "c": nota["c"],
                    "t_fin": nota["t"] + nota["dur"],
                    "sosteniendo": False,
                    "completado": False,
                    "acc_tick": 0.0,
                })

        restantes_holds = []
        for h in self.holds_activos:
            if h["sosteniendo"]:
                if not self.pulsadas[h["c"]]:
                    self._soltar_carril(h["c"], t_obj)
                else:
                    h["acc_tick"] += dt
                    while h["acc_tick"] >= HOLD_TICK_S and t_obj <= h["t_fin"] + HOLD_GRACE_S:
                        h["acc_tick"] -= HOLD_TICK_S
                        self.puntuacion += HOLD_PTS_TICK
                        self.vida = min(100.0, self.vida + HOLD_VIDA_TICK)
                        self.destello[h["c"]] = max(self.destello[h["c"]], 0.06)
                    if t_obj >= h["t_fin"]:
                        h["sosteniendo"] = False
                        h["completado"] = True
            if t_obj < h["t_fin"] + 0.15:
                restantes_holds.append(h)
        self.holds_activos = restantes_holds

        if self.vida <= 0.0:
            try:
                pygame.mixer.music.stop()
            except pygame.error:
                pass
            self._bgm_actual = None
            self.gano = False
            self.pantalla = "resumen"
            self.sincronizar_bgm()
            return

        if self.musica_on and t_c > 1.5 and not pygame.mixer.music.get_busy() and not self.holds_activos:
            self._bgm_actual = None
            self.gano = True
            self.pantalla = "resumen"
            self.sincronizar_bgm()

    def _dibujar_juicio_balatro(self, hud_der):
        if not self.juicio_actual or self.juicio_timer <= 0:
            return
        nombre, col = self.juicio_actual
        prog = 1.0 - max(0.0, min(1.0, self.juicio_timer / max(0.01, self.juicio_dur)))
        if prog < 0.18:
            escala = 1.0 + (prog / 0.18) * 0.24
        elif prog < 0.36:
            escala = 1.24 - ((prog - 0.18) / 0.18) * 0.28
        else:
            escala = 0.96 + ((prog - 0.36) / 0.64) * 0.04

        ang = math.sin(prog * math.pi * 3.0) * (7.5 * (1.0 - prog)) * (self.juicio_pulso or 1)
        rebot_y = -int(math.sin(min(1.0, prog * 2.2) * math.pi) * 8)

        badge = self.f_m.render(nombre, True, col)
        pad_x, pad_y = 14, 6
        box = pygame.Surface((badge.get_width() + pad_x * 2, badge.get_height() + pad_y * 2), pygame.SRCALPHA)
        pygame.draw.rect(box, (24, 26, 40, 240), box.get_rect(), border_radius=12)
        pygame.draw.rect(box, col, box.get_rect(), 2, border_radius=12)
        box.blit(badge, (pad_x, pad_y))

        box_rot = pygame.transform.rotozoom(box, ang, escala)
        if hud_der.x - box_rot.get_width() - 12 >= 18:
            pos_x = hud_der.x - 12 - box_rot.get_width() // 2
            pos_y = hud_der.centery + rebot_y
        else:
            pos_x = hud_der.centerx
            pos_y = hud_der.bottom + 14 + box_rot.get_height() // 2 + rebot_y

        rect_rot = box_rot.get_rect(center=(pos_x, pos_y))
        self.pant.blit(box_rot, rect_rot)

        if self.combo >= 2:
            etiqueta_combo = f"COMBO {self.combo}x"
            self.texto(
                etiqueta_combo,
                self.f_s,
                AMARILLO if self.combo >= 15 else BLANCO,
                (rect_rot.centerx, rect_rot.bottom + 12),
            )

    def dib_jugando(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        p = self.pant
        p.fill(BG)
        n_carriles = self.aj["modo"]
        carriles = CARRILES[n_carriles]
        ancho_c = ANCHO_CARRIL[n_carriles]
        tam_f = TAM_FLECHA[n_carriles]
        total_w = n_carriles * ancho_c
        x0 = (w - total_w) // 2
        x_fin_chart = x0 + total_w

        for i, (direc, col) in enumerate(carriles):
            c_x = x0 + i * ancho_c + ancho_c // 2
            carril_rect = pygame.Rect(x0 + i * ancho_c, 0, ancho_c, h)
            pygame.draw.rect(p, (16, 18, 26) if i % 2 == 0 else (20, 22, 32), carril_rect)
            pygame.draw.line(p, (34, 37, 52), (carril_rect.left, 0), (carril_rect.left, h), 1)
            modo = "brillo" if self.destello[i] > 0 else ("pulsada" if self.pulsadas[i] else "contorno")
            dibujar_flecha(p, c_x, RECEPTOR_Y, tam_f, direc, col, modo)

        t_obj = self._tiempo_cancion() + (self.aj["offset_ms"] / 1000.0)
        vel_px_s = 260 + self.aj["velocidad"] * 95

        for h_nota in self.holds_activos:
            if h_nota["completado"] or t_obj >= h_nota["t_fin"]:
                continue
            direc, col = carriles[h_nota["c"]]
            c_x = x0 + h_nota["c"] * ancho_c + ancho_c // 2
            y_ini = RECEPTOR_Y if h_nota["sosteniendo"] else RECEPTOR_Y + max(0.0, (h_nota["t_fin"] - HOLD_MIN_DUR - t_obj)) * vel_px_s
            y_fin = RECEPTOR_Y + (h_nota["t_fin"] - t_obj) * vel_px_s
            dibujar_cola_hold(p, c_x, y_ini, y_fin, ancho_c, col, sosteniendo=h_nota["sosteniendo"])

        for nota in self.notas[self.idx_nota:]:
            t_n, c_n, dur_n = nota["t"], nota["c"], nota["dur"]
            dt_n = t_n - t_obj
            y_n = RECEPTOR_Y + dt_n * vel_px_s
            y_cola_fin = RECEPTOR_Y + (t_n + dur_n - t_obj) * vel_px_s if dur_n > 0 else y_n
            if max(y_n, y_cola_fin) < -tam_f:
                continue
            if min(y_n, y_cola_fin) > h + tam_f:
                break
            direc, col = carriles[c_n]
            c_x = x0 + c_n * ancho_c + ancho_c // 2
            if dur_n > 0:
                dibujar_cola_hold(p, c_x, y_n, y_cola_fin, ancho_c, col, sosteniendo=False)
            dibujar_flecha(p, c_x, y_n, tam_f, direc, col, "nota")

        ancho_izq = min(330, max(200, x0 - 36))
        hud_izq = pygame.Rect(18, 18, ancho_izq, 56)
        self.tarjeta(hud_izq, activa=False, radio=14)
        self.texto(
            ajustar(self.f_p, self.cancion["titulo"] if self.cancion else "", max(120, ancho_izq - 32)),
            self.f_p,
            BLANCO,
            (hud_izq.x + 16, hud_izq.centery),
            "izq",
        )

        ancho_der = min(250, max(170, w - x_fin_chart - 36))
        hud_der = pygame.Rect(w - ancho_der - 18, 18, ancho_der, 82)
        self.tarjeta(hud_der, activa=False, radio=14)
        self.texto(f"{self.puntuacion} pts", self.f_m, BLANCO, (hud_der.right - 16, hud_der.y + 24), "der")
        self.texto(
            f"Combo {self.combo}x",
            self.f_s,
            ACENTO_ROSA if self.combo >= 10 else GRIS,
            (hud_der.right - 16, hud_der.y + 56),
            "der",
        )

        barra = pygame.Rect(cx - 220, h - 46, 440, 14)
        pygame.draw.rect(p, (34, 37, 52), barra, border_radius=999)
        vida_w = int(barra.w * (max(0.0, min(100.0, self.vida)) / 100.0))
        if vida_w > 0:
            col_vida = VERDE_APPLE if self.vida >= 45 else (AMARILLO if self.vida >= 25 else ACENTO_APPLE)
            pygame.draw.rect(p, col_vida, (barra.x, barra.y, max(12, vida_w), barra.h), border_radius=999)

        t_c = self._tiempo_cancion()
        if t_c < 0:
            num = max(1, math.ceil(-t_c))
            self.texto(str(num), self.f_xl, BLANCO, (cx, h // 2))
        else:
            self._dibujar_juicio_balatro(hud_der)

        if self.pausado:
            velo = pygame.Surface((w, h), pygame.SRCALPHA)
            velo.fill((10, 11, 16, 195))
            p.blit(velo, (0, 0))
            caja_pausa = pygame.Rect(cx - 310, h // 2 - 140, 620, 250)
            self.tarjeta(caja_pausa, activa=True, borde_color=BORDE_SUTIL, radio=20)
            self.texto("En pausa", self.f_l, BLANCO, (cx, h // 2 - 75))
            self.texto(
                "Enter / Espacio Continuar   ·   R Reiniciar   ·   Retroceso Menú",
                self.f_s,
                GRIS,
                (cx, h // 2 + 15),
            )

    # ───────────── RESUMEN ─────────────
    def ev_resumen(self, ev):
        if ev.type == pygame.KEYDOWN:
            if ev.key == pygame.K_r and self.cancion:
                self.empezar(self.cancion)
            elif ev.key in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_ESCAPE):
                self.pantalla = "menu"

    def dib_resumen(self):
        w, h = self.ancho, self.alto
        cx = w // 2
        self.fondo_apple()
        self.titulo(
            "¡Canción completada!" if self.gano else "Has perdido",
            ajustar(self.f_p, self.cancion["titulo"] if self.cancion else "", w - 180),
        )
        ancho_card = min(840, w - 120)
        card = pygame.Rect(cx - ancho_card // 2, 165, ancho_card, 210)
        self.tarjeta(card, activa=True, borde_color=VERDE_APPLE if self.gano else ACENTO_APPLE, radio=18)
        prec = (self.suma_prec / self.total_juicios * 100.0) if self.total_juicios else 0.0
        self.texto(
            f"Puntuación: {self.puntuacion}   ·   Precisión: {prec:.1f}%   ·   Max Combo: {self.max_combo}x",
            self.f_m,
            BLANCO,
            (cx, 225),
        )
        detalle = "   ".join(f"{k}: {v}" for k, v in self.conteo_juicios.items()) + f"   MISS: {self.fallos}"
        self.texto(detalle, self.f_p, GRIS, (cx, 295))
        self.texto("R Reintentar   ·   Enter / Esc Volver al menú", self.f_s, GRIS, (cx, h - 26))


if __name__ == "__main__":
    App().ejecutar()
