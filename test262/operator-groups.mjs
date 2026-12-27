// Splitting is an untrusted performance hint. The kernel checks original
// bytes and both lookaheads, including whether a newline occurred.
// Only generated file names and numeric indices appear in Lean syntax.
import assert from "node:assert/strict";

export function operatorGroups(body, target = 1400) {
  const groups = [];
  let start = 0;
  for (const { index } of body.matchAll(/\n(?=[ \t]*(?:if\s*\(|assert[.(]))/g)) {
    // Keep any line comment with its newline. Otherwise an arbitrary
    // continuation could still be part of that comment.
    let end = index;
    while (end > start) {
      const begin = body.lastIndexOf("\n",end-1)+1;
      if (!body.slice(begin,end).trimStart().startsWith("//")) break;
      if (!begin) { end = 0; break; }
      end = begin-1;
    }
    if (end - start < target) continue;
    groups.push(body.slice(start,end));
    start = end;
  }
  groups.push(body.slice(start));
  assert.equal(groups.join(""),body);
  return groups;
}

export function operatorReplay(template,id,body,save,sequence = false) {
  assert.match(id,/^Case[0-9]+$/);
  const groups = operatorGroups(body);
  assert.ok(groups.length >= 1 && groups.length <= 256);
  const frames = groups.map((text,i) => {
    save(id + ".group" + i,text);
    return "a" + i;
  });
  // Stateful programs need only syntax checkpoints. Each mode must
  // produce exactly the program we pass to the single whole-script run.
  const ns = sequence ? "BinaryScript.Sequence" : "BinaryScript.Block";
  const type = ns + (sequence ? ".Part" : ".Frame");
  const snapshot = sequence ? "binarySequenceSnapshot%" : "binaryBlockSnapshot%";
  const defs = frames.map((name,i) =>
    "def " + name + " : " + type + " := { (" + snapshot + ' "Case0.group' + i +
      '") with text := include_str "Case0.group' + i + '" }');
  const checks = frames.flatMap((name,i) => {
    const before = i ? frames[i-1] + ".after" : "false";
    const next = i+1 < frames.length ? "(some " + frames[i+1] + ".first)" : "none";
    return (sequence ? ["false","true"] : [""]).map(mode =>
      "theorem checked" + i + mode + " : " + name + ".Verified " + before + " " + next
      + (mode ? " " + mode : "") + " := by\n  unfold " + type + ".Verified\n  kernel_rfl");
  });
  const proof = frames.reduceRight((rest,_,i) => type + ".join checked" + i +
    (sequence ? "false checked" + i + "true" : "") + " (" + rest + ")", ns + ".empty _");
  return template.replace("GROUP_DEFINITIONS",defs.join("\n"))
    .replace("GROUP_BODY",frames.reduceRight((s,name) => name + ".text ++ (" + s + ")", '""'))
    .replace("GROUP_PROGRAM",frames.reduceRight((s,name) => name + ".program ++ (" + s + ")", "[]"))
    .replace("GROUP_CHECKS",checks.join("\n"))
    .replace("GROUP_CHAIN",proof);
}
