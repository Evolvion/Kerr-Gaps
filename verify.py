"""Run the checks for How close can a slowly rotating fluid star come to Kerr?"""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
GROUPS = {
    "core": ("enclose", "ratio", "quad_sign", "sharp_outer", "sharp_inner",
             "near_f", "energy", "trial"),
    "symbolic": ("response_algebra", "quad_algebra", "sharp_outer_algebra",
                 "sharp_inner_algebra", "near_f_algebra", "selection"),
    "stars": ("regular",),
}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=GROUPS, help="run just one group")
    args = parser.parse_args()
    groups = [args.only] if args.only else list(GROUPS)
    if "symbolic" in groups:
        try:
            import sympy
        except ModuleNotFoundError:
            parser.error("Install requirements.txt for symbolic checks or run --only core.")
        print("SymPy", sympy.__version__)
    count = 0
    for group in groups:
        for name in GROUPS[group]:
            script = HERE / "checks" / (name + ".py")
            print(f"\n[{group}] {script.name}", flush=True)
            subprocess.run([sys.executable, "-B", str(script)], cwd=HERE, check=True)
            count += 1
    print(f"\nPassed {count} check scripts. Analytic arguments require separate review.")


if __name__ == "__main__":
    main()
