"""Run the file adapter for the checked English request reports."""
from pathlib import Path
import subprocess
import tempfile


def run(path, policy, code):
    result = subprocess.run(
        ["lean", "-j1", "-s", "65536", "-DwarningAsError=true", "--run",
         "JSourceCallReportMain.lean", policy, str(path)],
        capture_output=True, timeout=90,
    )
    message = (result.stdout + result.stderr).decode("utf8")
    if result.returncode != code:
        raise AssertionError((path, policy, code, result.returncode, message))
    return message


def main():
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "policy.js"
        source.write_bytes(
            b'(function(x){"use strict";return x;})(this,\n'
            b"(function(x){'use strict';return x;})("
            b"(function(x){'use strict';for(;x;x=false){continue;}return x;})(this)))"
        )
        permitted = run(source, "allow", 0)
        assert permitted == "All requests permitted. The expression returns globalThis.\n", permitted
        denied = run(source, "beforeReset", 1)
        print(denied, end="")
        assert denied.startswith("Loop test after update denied at 2:70–2:71  bytes [113,114)\n"), denied
        assert "Request 3 in execution order, call 3 in source order" in denied
        assert "root > argument 2 > argument 1" in denied
        lines = denied.splitlines()
        row = next(i for i, text in enumerate(lines) if text.startswith("2 | "))
        assert lines[row + 1].index("~") == lines[row].index(";x;") + 1
        assert lines[row + 1].count("~") == 1
        assert "Unknown policy." in run(source, "unknown", 2)
        source.write_bytes(b' \r\n\t(function(x){"use strict";\rreturn x;})(this)')
        output = run(source, "deny", 1)
        assert output.startswith("Function call denied at 2:2–3:18  bytes [4,48)"), output
        assert "  |     ~~~~~~~~~~~~~~~~~~~~~~~~~~\n" in output
        source.write_bytes(b"(function(x){return x;})(this)")
        assert "No location is available." in run(source, "allow", 2)
        source.write_bytes(b"\xff")
        assert "not valid UTF-8" in run(source, "allow", 2)
        source.write_bytes(b"this" + b" " * 4093)
        assert "exceeds 4096 bytes" in run(source, "allow", 2)
        print("Checked English policy reports on the original bytes.")


if __name__ == "__main__":
    main()
