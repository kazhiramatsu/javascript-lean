import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { sha256, verifiedArchive } from "./inventory.mjs";

test("the cached input must match the pin before extraction", t => {
  const cache = mkdtempSync(join(tmpdir(), "test262-cache-"));
  t.after(() => rmSync(cache, {recursive:true, force:true}));
  const scratch = mkdtempSync(join(cache, "fetch-"));
  const pin = {revision:"b".repeat(40), archiveSha256:sha256("valid")};
  const load = fetch => verifiedArchive(cache, scratch, pin, fetch);
  const fetch = (url, path) => {
    assert.equal(url, "https://codeload.github.com/tc39/test262/tar.gz/" + pin.revision);
    writeFileSync(path, "valid");
  };
  const failed = (_,file) => writeFileSync(file,"truncated");
  assert.throws(() => load(failed), /unexpected Test262 archive/);
  assert.ok(!existsSync(join(cache,"source.tar.gz")));
  const path = load(fetch);
  assert.equal(load(() => assert.fail("downloaded a warm cache")),path);
  writeFileSync(path, "damaged");
  assert.throws(() => load(failed), /unexpected Test262 archive/);
  assert.equal(readFileSync(path, "utf8"), "damaged");
  assert.equal(readFileSync(load(fetch), "utf8"), "valid");
});
