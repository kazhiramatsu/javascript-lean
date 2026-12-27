// The input manifest supplies the name of a proposed UCD entry. The proof
// checks its spellings in the raw calls, its digits in the arrays and its
// membership intervals. Source text never enters the Lean program.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import data from "./property-additions.json" with { type: "json" };

const root = "test/built-ins/RegExp/property-escapes/generated/";
const catalogue = new Map(data.properties.map((record,code) =>
  [root + record.names[0].replace("=", "_-_") + ".js", { ...record, code }]));
assert.equal(catalogue.size, 441);

export const isPropertyScript = path => catalogue.has(path);
export const changedProperty = path => {
  const spec = catalogue.get(path);
  return Boolean(spec?.introduced || spec?.add);
};

export function propertyObservation(path) {
  if (!changedProperty(path)) return undefined;
  return catalogue.get(path).introduced ? "parse SyntaxError" : "Test262Error";
}

export function propertyFiles(observed) {
  assert.ok(["parse SyntaxError", "Test262Error"].includes(observed));
  return [...catalogue.keys()].filter(path => propertyObservation(path) === observed).sort();
}

export function validateProperty(row) {
  const { path } = row;
  assert.ok(catalogue.has(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features],
    ["positive",null,[],["regexp-unicode-property-escapes"]],path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.includes,["regExpUtils.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","regExpUtils.js"],path);
}

function splitBlock(text) {
  const single = "  loneCodePoints: [", pair = "  ranges: [";
  const p = text.indexOf(single), q = text.indexOf(pair), r = text.indexOf("\n});");
  assert.ok(p > 0 && q > p && r > q);
  const begin = p + single.length, range = q + pair.length;
  function end(i) {
    assert.equal(text[i],"]");
    return text.slice(i-3,i) === "\n  " ? i-3 : i;
  }
  const mid = end(text.lastIndexOf("]",q));
  const last = end(text.lastIndexOf("]",r));
  const fields = [text.slice(0,begin),text.slice(begin,mid),text.slice(mid,range),
    text.slice(range,last),text.slice(last)];
  assert.equal(fields.join(""),text);
  return fields;
}

export function propertyReplay(template, id, row, body, save) {
  assert.ok(typeof id === "string" && /^Case[0-9]+$/.test(id));
  validateProperty(row);
  const spec = catalogue.get(row.path), any = spec.names[0] === "Any";
  const at = body.indexOf(any ? "\nassert(\n" : "\nconst nonMatchSymbols =");
  assert.ok(at > 0,row.path);
  const code = [], slices = [];
  const emit = line => code.push(line);
  function literal(key,text) {
    assert.match(key,/^[A-Za-z0-9]+$/);
    const file = id + "." + key + ".slice";
    save(file,text);
    slices.push(text);
    emit('def ' + key + ' := include_str "' + file + '"');
    return '"' + file + '"';
  }
  function field(key,source,pairs) {
    const rows = source.split(/(?=,\n    )/);
    const item = pairs ? "interval" : "point";
    const elaborator = pairs ? "propertyRanges%" : "propertyPoints%";
    const type = pairs ? "Intervals" : "List Nat";
    const segments = [];
    for (let i = 0; i < rows.length; i += 96) {
      const name = key + i;
      const path = literal(name,rows.slice(i,i+96).join(""));
      emit("def " + name + "Data : " + type + " := " + elaborator + " " + path);
      emit("theorem " + name + "Ok : " + name + " = Spelling.part Spelling." + item +
        " " + (i === 0) + " " + name + "Data := by kernel_rfl");
      segments.push([name, name + "Data", name + "Ok"]);
    }
    function join(lo,hi) {
      if (hi === lo+1) return segments[lo];
      const m = Math.floor((lo+hi)/2);
      const a = join(lo,m), b = join(m,hi);
      return ["(" + a[0] + " ++ " + b[0] + ")", "(" + a[1] + " ++ " + b[1] + ")",
        "(Spelling.join " + a[2] + " " + b[2] + " (by kernel_rfl))"];
    }
    return join(0,segments.length);
  }
  function block(label,negative,text) {
    const [head,singles,gap,rs,tail] = splitBlock(text);
    const a = label + "Head", b = label + "Gap", c = label + "End";
    literal(a,head);
    const [singleText,ns,singleProof] = field(label + "Single",singles,false);
    literal(b,gap);
    const [rangesText,spans,rangesProof] = field(label + "Range",rs,true);
    literal(c,tail);
    const list = label + "Block", bound = label + "Bound";
    emit("def " + list + " : Block := ⟨" + ns + ", " + spans + "⟩");
    emit("def " + label + "Text := Spelling.assemble " + [a,singleText,b,rangesText,c].join(" "));
    emit("theorem " + a + "Ok : " + a + " = Spelling.introText " + negative + " := by kernel_rfl");
    emit("theorem " + b + "Ok : " + b + " = Spelling.between " + list + ".single.isEmpty := by kernel_rfl");
    emit("theorem " + c + "Ok : " + c + " = Spelling.finish " + negative +
      " (entry code).names " + list + ".ranges.isEmpty := by kernel_rfl");
    emit("theorem " + bound + " : " + label + "Text = Spelling.build " + negative +
      " (entry code).names " + list + " :=");
    emit("  Spelling.built " + a + "Ok " + singleProof + " " + b + "Ok " + rangesProof + " " + c + "Ok");
  }
  block("included",false,body.slice(0,at));
  emit("def included := includedBlock");
  emit("theorem includedSpelling : includedText = Spelling.build false (entry code).names included := includedBound");
  if (any) {
    literal("excludedText",body.slice(at));
    emit("def excluded : Option Block := none");
  } else {
    block("excluded",true,body.slice(at));
    emit("def excluded : Option Block := some excludedBlock");
  }
  emit("theorem excludedSpelling : excludedText = Spelling.endText (entry code).names excluded := " +
    (any ? "by kernel_rfl" : "excludedBound"));
  assert.equal(slices.join(""),body,row.path);
  return template.replace("SLOT",String(spec.code)).replace("SEGMENTS",code.join("\n"));
}

// Each list puts isolated code points before ranges, so the numerically
// smallest change need not be the first discrepancy in the actual input.
export function firstChange(text, ranges) {
  for (const symbol of text) {
    const n = symbol.codePointAt(0);
    let lo = 0, hi = ranges.length;
    while (lo < hi) {
      const k = (lo + hi) >>> 1;
      if (n < ranges[k][0]) hi = k;
      else if (n > ranges[k][1]) lo = k+1;
      else return { symbol, point: "U+" + n.toString(16).toUpperCase().padStart(6,"0") };
    }
  }
  assert.fail("missing witness for the Unicode version difference");
}

export function observePropertyDifference(row, source, fresh) {
  validateProperty(row);
  const { path } = row;
  assert.ok(changedProperty(path),path);
  const { names, introduced, add, remove } = catalogue.get(path);
  const pos = names.map(name => "\\p{" + name + "}");
  for (const mode of row.modes) {
    const label = path + " in " + mode;
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    if (introduced) {
      const message = "Invalid regular expression: /^" + pos[0] + "+$/u: Invalid property name";
      assert.throws(() => new Script(text, { filename: path }),
        { name: "SyntaxError", constructor: SyntaxError, message }, label);
      continue;
    }
    const script = new Script(text, { filename: path });
    const expected = add.length ? [pos[0]] : [...pos, "\\P{" + names[0] + "}"];
    const ctx = fresh(), error = ctx.Test262Error, seen = [];
    let witness;
    ctx.testPropertyEscapes = new Proxy(ctx.testPropertyEscapes, {
      apply(fn, self, args) {
        const [re, input, expression] = args;
        assert.equal(expression, expected[seen.length],label);
        assert.equal(re.source,"^" + expression + "+$",label);
        assert.equal(re.flags,"u",label);
        assert.equal(typeof input,"string",label);
        seen.push(expression);
        if (seen.length === expected.length) {
          const { symbol, point } = firstChange(input,add.length ? add : remove);
          assert.equal(re.test(symbol),false,label);
          witness = "`" + expression + "` should match " + point + " (`" + symbol + "`)";
        }
        return Reflect.apply(fn,self,args);
      },
    });
    assert.throws(() => script.runInContext(ctx,{ timeout: 8000 }), e => {
      assert.equal(e?.constructor,error,label);
      assert.ok(e instanceof error,label);
      assert.equal(e.message,witness,label);
      return true;
    },label);
    assert.deepEqual(seen,expected,label);
    assert.ok(witness,label);
  }
  return row.modes.length;
}
