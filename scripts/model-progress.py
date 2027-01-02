"""Publish the local JSCert proof inventory from its first recorded version."""
import argparse
import csv
import hashlib
import io
import math
import re
import subprocess
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs/benchmarks"
HISTORY = DOCS / "models.csv"
LEDGER = "jscert/models.csv"
AUDIT = "jscert/JModelAudit.lean"
JST = timezone(timedelta(hours=9))
COLUMNS = ("commit", "time_jst", "ledger_sha256", "registrations", "local", "judgments", "covered")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def inspect(source, audit):
    rows = list(csv.DictReader(io.StringIO(source.decode("utf8"))))
    names = {r["registration"] for r in rows}
    require(rows and len(rows) == len(names), "missing or repeated model registration")
    audited = set(re.findall(r"^#print axioms (\S+)$", audit.decode("utf8"), re.M))
    local = [r for r in rows if r["scope"] == "local"]
    for row in rows:
        require(row["scope"] in ("local", "inventory"), "unknown scope")
        for field in ("theorem", "common_judgment", "observation", "premises"):
            require(bool(row[field]) == (row["scope"] == "local"), "partial local registration")
        if row["theorem"]:
            require(row["theorem"] in audited, "missing audit for " + row["theorem"])
    keys = [(r["registration"], r["judgment"]) for r in rows]
    counts = (len(rows), len(local), len({r["judgment"] for r in rows}),
              len({r["judgment"] for r in local}))
    return keys, (hashlib.sha256(source).hexdigest(), *counts)


def collect(revision):
    def git(*args):
        return subprocess.check_output(["git", "--no-pager", *args], cwd=ROOT)

    require(git("rev-parse", "--is-shallow-repository").strip() == b"false",
            "record the graph from a full checkout")
    tip = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    entries = git("log", "--first-parent", "--reverse", "--format=%H %cI", tip, "--", LEDGER)
    result = []
    baseline = None
    for item in entries.decode().splitlines():
        sha, date = item.split()
        keys, numbers = inspect(git("show", sha + ":" + LEDGER), git("show", sha + ":" + AUDIT))
        if baseline is None:
            baseline = keys
        require(keys == baseline, "new registration basis, start a separate series")
        when = datetime.fromisoformat(date).astimezone(JST).isoformat()
        result.append((sha, when, *numbers))
    return result


def encode(rows):
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(COLUMNS)
    writer.writerows(rows)
    return out.getvalue()


def history():
    reader = csv.reader(io.StringIO(HISTORY.read_text(encoding="utf8")))
    require(tuple(next(reader)) == COLUMNS, "invalid model series columns")
    return [(sha, when, digest, *map(int, counts)) for sha, when, digest, *counts in reader]


def validate(rows):
    require(rows and len(rows) == len({r[0] for r in rows}), "empty or duplicate revision")
    for sha, stamp, digest, total, local, unique, covered in rows:
        require(re.fullmatch("[0-9a-f]{40}", sha) and re.fullmatch("[0-9a-f]{64}", digest),
                "bad revision or ledger hash")
        require(datetime.fromisoformat(stamp).tzinfo == JST, "model dates must use JST")
        require((total, unique) == (rows[0][3], rows[0][5]), "inconsistent registration basis")
        require(0 <= covered <= unique <= total and covered <= local <= total,
                "inconsistent model counts")
    _, current = inspect((ROOT / LEDGER).read_bytes(), (ROOT / AUDIT).read_bytes())
    require(rows[-1][2:] == current, "model history needs a new recorded revision")


def chart(rows):
    n = len(rows)
    first, last = rows[0][1][:10], rows[-1][1][:10]
    _, _, _, total, local, unique, covered = rows[-1]
    maximum = max(200, 200 * math.ceil(max(r[4] for r in rows) / 200))
    w, h = 848, 355
    left, right, top, bottom = 76, 753, 129, 282

    def x(i):
        return left + (right - left) * i / max(n - 1, 1)

    def y(count):
        return bottom - (bottom - top) * count / maximum

    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" '
        'role="img" aria-labelledby="title desc">',
        '<title id="title">JSCert model integration over time</title>',
        f'<desc id="desc">All {n} ledger revisions from {first} to {last} JST. '
        f'{local:,} of {total:,} registrations have a local proof. These cover {covered:,} of '
        f'{unique:,} distinct judgments. Counts are independent of Test262 file totals.</desc>',
        """<style>
    svg { --bg:#fff; --ink:#172733; --muted:#516470; --line:#dae2e7; --green:#087655; --blue:#205f9e }
    @media(prefers-color-scheme:dark) {
      svg { --bg:#0d1117; --ink:#ecf2f8; --muted:#a9b9ca; --line:#354151; --green:#64d8ad; --blue:#8fc6ff }
    }
    text { fill:var(--ink); font:15px -apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif; font-variant-numeric:tabular-nums }
    .heading { font-size:18px; font-weight:600 }
    .number { font-size:28px; font-weight:600 }
    .label { fill:var(--muted); font-size:14px }
    .green { fill:var(--green) }
    .blue { fill:var(--blue) }
    .grid { stroke:var(--line) }
    .end { font-weight:600 }
    </style>""",
        '<rect width="100%" height="100%" fill="var(--bg)"/>',
        '<text x="25" y="31" class="heading">JSCert · Local proofs for registered models</text>',
        f'<text x="822" y="31" class="label" text-anchor="end">{first} to {last} JST</text>',
    ]
    for xpos, style, number, label in [
        (25, "green", f"{local:,} / {total:,}", "registrations with a proof"),
        (312, "blue", f"{covered:,} / {unique:,}", "distinct judgments covered"),
        (618, "", f"{total - local:,}", "registrations remaining"),
    ]:
        out.append(f'<text x="{xpos}" y="73" class="number {style}">{number}</text>')
        out.append(f'<text x="{xpos}" y="96" class="label">{label}</text>')
    for step in range(5):
        count = maximum * step // 4
        cy = y(count)
        out.append(f'<path d="M{left} {cy}H{right}" class="grid"/>')
        out.append(f'<text x="63" y="{cy + 5}" class="label" text-anchor="end">{count:,}</text>')
    # Retain every point, including changes to an observation with no change in count.
    for col, color, label in [(4, "green", "Registrations"), (6, "blue", "Judgments")]:
        points = " ".join(f"{x(i):.2f},{y(row[col]):.2f}" for i, row in enumerate(rows))
        dash = ' stroke-dasharray="7 4"' if color == "blue" else ""
        out.append(f'<polyline points="{points}" fill="none" stroke="var(--{color})" '
                   f'stroke-width="3" stroke-linejoin="round"{dash}><title>{label}</title></polyline>')
        cy = y(rows[-1][col])
        out.append(f'<circle cx="{right}" cy="{cy:.2f}" r="4" class="{color}"/>')
        out.append(f'<text x="{right+13}" y="{cy+5:.2f}" class="end {color}">{rows[-1][col]:,}</text>')
    for tick in range(5):
        i = round((n-1) * tick / 4)
        out.append(f'<text class="label" text-anchor="middle" x="{x(i):.2f}" y="305">{i+1}</text>')
    out.append(f'<text x="25" y="337" class="label">All {n} ledger revisions · equally spaced in commit order</text>')
    out.append('<path d="M505 332h22" stroke="var(--green)" stroke-width="3"/>')
    out.append('<text x="536" y="337" class="label">Registrations</text>')
    out.append('<path d="M671 332h22" stroke="var(--blue)" stroke-width="3" stroke-dasharray="6 3"/>')
    out.append('<text x="702" y="337" class="label">Judgments</text>')
    out.append('</svg>')
    return "\n".join(out) + "\n"


def main():
    args = argparse.ArgumentParser(description=__doc__)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--record", metavar="REV", help="rebuild history to REV and write both files")
    mode.add_argument("--write", action="store_true", help="redraw from the recorded history")
    opts = args.parse_args()
    rows = collect(opts.record) if opts.record else history()
    validate(rows)
    for path, content in [(HISTORY, encode(rows)), (DOCS / "models.svg", chart(rows))]:
        if opts.record or opts.write:
            path.write_bytes(content.encode("utf8"))
        else:
            require(path.read_bytes() == content.encode("utf8"), "stale " + path.name)
    print("Model history", len(rows), "revisions through", rows[-1][0])


if __name__ == "__main__":
    main()
