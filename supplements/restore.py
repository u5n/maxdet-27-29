"""Verify the two published source trees and restore their single omitted file."""
import argparse
import hashlib
from pathlib import Path
import shutil
import tempfile
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = "dfc85e33036eb1b7f4cfe15272caa969e8e5ab183e0166b6b9c28bfb6ee3d92b"
SIZE = 89678527
MEMBER = "MaxDetLean/evidence.zip"
EVIDENCE = ROOT / MEMBER
URL = "https://github.com/u5n/maxdet-27-29/releases/download/v2.0.0/MaxDetLean.zip"
MANIFESTS = {
    "MaxDetLean": "26d5b3e0b77ef4c62c2cf3576ad49944cdc7dcea81a3017f45a9b5e31bfd3cc4",
    "Closure": "563cdd489ec1dbe6b05595a788625e42d8af0e9c4cca26b3ebd46540d00ff4dd",
}


def check(path, expected):
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {path}")


def check_sources():
    evidence_hash = None
    for folder, digest in MANIFESTS.items():
        directory = ROOT / folder
        if directory.resolve() != directory:
            raise ValueError(f"Unexpected redirected directory: {directory}")
        manifest = directory / "MANIFEST.sha256"
        check(manifest, digest)
        for line in manifest.read_text(encoding="utf-8").splitlines():
            expected, name = line.split("  ", 1)
            path = directory / name
            if path == EVIDENCE:
                evidence_hash = expected
            else:
                check(path, expected)
    if not evidence_hash:
        raise ValueError("The published manifest is missing the evidence entry")
    return evidence_hash


def restore(archive, evidence_hash):
    check(archive, ARCHIVE)
    with zipfile.ZipFile(archive) as bundle:
        # Read only the expected member from the pinned release.
        with bundle.open(MEMBER) as source, tempfile.TemporaryDirectory(dir=EVIDENCE.parent) as tmp:
            path = Path(tmp) / "evidence.zip"
            with path.open("xb") as stream:
                shutil.copyfileobj(source, stream)
            check(path, evidence_hash)
            # Exclusive creation works on cloud drives without hard links.
            with path.open("rb") as verified, EVIDENCE.open("xb") as out:
                try:
                    shutil.copyfileobj(verified, out)
                    out.flush()
                except BaseException:
                    out.close()
                    EVIDENCE.unlink(missing_ok=True)
                    raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--archive", type=Path, help="Path to the v2.0.0 MaxDetLean.zip")
    group.add_argument("--download", action="store_true", help="Fetch the public GitHub release")
    options = parser.parse_args()
    evidence_hash = check_sources()
    if EVIDENCE.is_symlink():
        raise ValueError("Refusing a symbolic link at the evidence path")
    if not EVIDENCE.exists():
        if options.archive:
            restore(options.archive, evidence_hash)
        elif options.download:
            with tempfile.TemporaryDirectory() as tmp:
                archive = Path(tmp) / "MaxDetLean.zip"
                with urllib.request.urlopen(URL, timeout=180) as response, archive.open("xb") as out:
                    shutil.copyfileobj(response, out)
                if archive.stat().st_size != SIZE:
                    raise ValueError("The downloaded release has an unexpected size")
                restore(archive, evidence_hash)
        else:
            parser.error("Sources verified. Supply --archive or --download to restore evidence.zip.")
    check(EVIDENCE, evidence_hash)
    print("Both supplement manifests and all files match release v2.0.0.")


if __name__ == "__main__":
    main()
