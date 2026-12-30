import { strict as assert } from 'node:assert';
import { test } from 'node:test';
import { createContext, runInContext } from 'node:vm';
import { defaultCaseReference, localeCaseInputs, observeLocaleUnicode } from './string-locale-unicode.mjs';

test('Unicode table handles expansions, contextual case, and UTF-16 boundaries', () => {
  assert.equal(defaultCaseReference('lower', 'D\u180e\u03a3'), 'd\u180e\u03c2');
  assert.equal(defaultCaseReference('lower', 'G\u03a3\u0345G'), 'g\u03c3\u0345g');
  assert.equal(defaultCaseReference('upper', '\ufb04\u00df'), 'FFLSS');
  assert.equal(defaultCaseReference('lower', '\u0130'), 'i\u0307');
  assert.equal(defaultCaseReference('lower', '\ud801\udc01\udc00'), '\ud801\udc29\udc00');
  assert.equal(defaultCaseReference('upper', '\u01ce\u01cd'), '\u01cd\u01cd');
});

const one = 'assert.sameValue(\n  "F\\u03A3".toLocaleLowerCase(),\n  "ignored", "example"\n);';
const source = '/*--- synthetic ---*/\n// ' + one.replaceAll('\n', '') + '\n' + Array(6).fill(one).join('\n');
const path = 'test/built-ins/String/prototype/toLocaleLowerCase/Final_Sigma_U180E.js';

test('capture subjects only, consume whole statements and skip line comments', () => {
  assert.deepEqual(localeCaseInputs('//ignored\r\n' + one), [['lower', 'F\u03a3']]);
  for (const body of [
    one + ' throw 0;', one.replace('()', '("tr")'), one.replace('\\u03A3', '\\u{03A3}'),
    one.replace('"example"', 'sideEffect()'), one.replace('Locale', ''), '// empty',
  ]) assert.throws(() => localeCaseInputs(body));
});

test('reject changes in locale, actual mapping and direction', () => {
  const ctx = createContext({}, { codeGeneration: { strings: false, wasm: false } });
  runInContext('Intl.DateTimeFormat = class { resolvedOptions(){return {locale:"en-US"}} }', ctx);
  assert.deepEqual(observeLocaleUnicode(ctx, path, source), {
    locale: 'en-US', unicode: process.versions.unicode, lower: 6, upper: 0,
  });
  assert.throws(() => observeLocaleUnicode(ctx, path, source.replaceAll('Lower', 'Upper')));
  assert.throws(() => observeLocaleUnicode(ctx, path, source + one));
  assert.throws(() => observeLocaleUnicode(ctx, path + '.bak', source));
  runInContext('String.prototype.toLocaleLowerCase = () => "ignored"', ctx);
  assert.throws(() => observeLocaleUnicode(ctx, path, source));
  runInContext('Intl.DateTimeFormat = class { resolvedOptions(){return {locale:"tr-TR"}} }', ctx);
  assert.throws(() => observeLocaleUnicode(ctx, path, source), /en-US/);
});
