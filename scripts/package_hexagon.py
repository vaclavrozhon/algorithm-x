#!/usr/bin/env python3
"""Package the manuscript's TeX sources for a separate Hexagon submission."""

import argparse
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile


def main():
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=root / "dist" / "hexagon" / "algorithm-x-sources.zip",
    )
    args = parser.parse_args()
    sources = sorted((root / "paper").glob("*.tex"))
    if not any(source.name == "algorithm_x.tex" for source in sources):
        parser.error("The main source algorithm_x.tex is missing.")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(args.output, "w", compression=ZIP_DEFLATED) as archive:
        for source in sources:
            archive.write(source, arcname=source.name)
    print(f"Packaged {len(sources)} TeX sources: {args.output}")


if __name__ == "__main__":
    main()
