import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { basisFor, prepareBases } from "./bases.mjs";

test("only known template names select a proof prelude", () => {
  for (const forged of [null, "../ReplaySearch", "toString", "ArrayScript\nimport Lean", "__proto__"]) {
    assert.throws(() => basisFor(forged), /missing proof prelude/);
  }
  assert.notEqual(basisFor("ArrayScript"), basisFor("ArraySearch"));
  assert.notEqual(basisFor("ArraySearch"), basisFor("Negative"));
});

function worker(fn) {
  const dir = mkdtempSync(join(tmpdir(), "js-lean-bases-"));
  const src = path => readFileSync(new URL("../" + path, import.meta.url), "utf8");
  try {
    fn({ dir, src });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("workers prepare only the groups they need and reuse each one within the worker", () => {
  const calls = [];
  for (let i = 0; i < 2; i++) worker(({ dir, src }) => {
    const select = prepareBases({ dir, src, lean(unit, args, input, cwd) {
      assert.equal(input, "");
      assert.equal(cwd, dir);
      assert.deepEqual(args, ["-o", unit + ".olean", unit + ".lean"]);
      const code = readFileSync(join(dir, args[2]), "utf8");
      assert.equal(code, src("test262/" + (unit === "ReplayBasis" ? "Prelude" : unit) + ".lean"));
      assert.doesNotMatch(code, /include_str|Case\d+\./);
      calls.push(unit);
      return "";
    }});
    const settings = src("test262/Replay.lean");
    const a = select("ArrayScript");
    assert.equal(a, "import " + basisFor("ArrayScript") + "\n\n" + settings);
    assert.equal(select("IsArrayScript"), a);
    assert.equal(select("ArrayScript"), a);
    assert.throws(() => select("Case0.raw"));
    assert.equal(select("ArraySearch"), "import " + basisFor("ArraySearch") + "\n\n" + settings);
  });
  const once = ["ReplayBasis", basisFor("ArrayScript"), basisFor("ArraySearch")];
  assert.deepEqual(calls, [...once, ...once]);
});

test("unexpected compiler output leaves a prelude unprepared", () => {
  worker(({ dir, src }) => {
    let attempts = 0;
    const select = prepareBases({ dir, src, lean(unit) {
      if (unit === "ReplayBasis") return "";
      attempts++;
      return "warning";
    }});
    for (let i = 0; i < 2; i++) assert.throws(() => select("ArraySearch"), /unexpected output/);
    assert.equal(attempts, 2);
  });
});
