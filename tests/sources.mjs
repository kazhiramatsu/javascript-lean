// Generate only these closed expressions. The Lean transcript supplies no code.
const cases = new Set();
const add = e => cases.add('export function f(x){return ' + e + ';}');
const atoms = ['x', 'true', 'false', 'null', 'undefined', 'NaN', 'Infinity', '-Infinity',
  '0', '-0', '+0', '1', '9007199254740993', '-9007199254740993', '1' + '0'.repeat(350),
  '-0n', '0n', '-1n', '88888888888888888888888n', '""', '"a"', '"😀"', '"\\uD800"',
  '"\\u{1F600}"', '"\\xff\\n\\0"', '"\\\r\nx"', '"\u2028"', '"\\\u2029a"',
  'Object.is(x, -0)', 'Object.is(x, +0)', 'Number.isFinite(x)', 'Number.isNaN(x)',
  'x === null', 'x === undefined', 'x == null', 'x != null', 'x !== undefined', 'x === 0',
  'x !== -0', 'x?.length', 'x.length', 'x[0]', 'x?.[0]', 'x.length > 0',
  'x[7]', 'x?.[7]', 'x.length > 7', '!x', '!!x', '!(x === -0)'];
for (const a of atoms) add(a);
for (let i = 0; i < atoms.length; i++) {
  const a=atoms[i], b=atoms[(i*3+2)%atoms.length], c=atoms[(i*7+5)%atoms.length];
  add(a+' && '+b+' || '+c);
  add(a+' || '+b+' && '+c);
  add(a+' || '+b+' || '+c);
  add(a+' && '+b+' && '+c);
  add(a+' ?? '+b+' ?? '+c);
  add('('+a+' || '+b+') ?? '+c);
  add(a+' && ('+b+' ?? '+c+')');
  add(a+' ?? ('+b+' || '+c+')');
  add(a+' ? '+b+' : '+c);
  add(a+' ? '+b+' ?? x : '+c+' || x');
  add(a+' ?? '+b+' ? '+c+' : !x');
  add('!('+a+' ? '+b+' && x : '+c+' || x)');
  add(a+' ? '+b+' ? '+c+' : x : -0');
  add(a+' ? '+b+' : '+c+' ? x : "?"');
}
for (let i=0;i<8;i++) {
  add('x?.['+i+'] ?? false');
  add('x == null || x.length > '+i+' ? x?.['+i+'] : "short"');
  add('!(x == null) && x.length > '+i+' && x['+i+']');
}

export const sources = Array.from(cases);
