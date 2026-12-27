import Test262TemporalWall
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalWall.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem accepted : checked r#"const validStringsForOffsetUseIgnore = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["ignore","use"]) {
  for (const arg of validStringsForOffsetUseIgnore) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
}
const validStringsForOffsetPreferReject = ["2021-05-06T11:00+02:30[+02:30]"];
const invalidStringsForOffsetPreferReject = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["reject","prefer"]) {
  for (const arg of validStringsForOffsetPreferReject) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
  for (const arg of invalidStringsForOffsetPreferReject) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), `bad ${offset} ${arg}`);
  }
}
const invalidStrings = ["+275761-06-15T12:00Z[UTC]"];
for (const offset of ["prefer","use"]) {
  for (const arg of invalidStrings) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), "max");
  }
}"# = some true := by kernel_rfl

theorem earlyReject : checked r#"const validStringsForOffsetUseIgnore = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["reject","use"]) {
  for (const arg of validStringsForOffsetUseIgnore) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
}
const validStringsForOffsetPreferReject = ["2021-05-06T11:00+02:30[+02:30]"];
const invalidStringsForOffsetPreferReject = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["reject","prefer"]) {
  for (const arg of validStringsForOffsetPreferReject) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
  for (const arg of invalidStringsForOffsetPreferReject) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), `bad ${offset} ${arg}`);
  }
}
const invalidStrings = ["+275761-06-15T12:00Z[UTC]"];
for (const offset of ["prefer","use"]) {
  for (const arg of invalidStrings) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), "max");
  }
}"# = some false := by kernel_rfl

theorem missedError : checked r#"const validStringsForOffsetUseIgnore = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["ignore","use"]) {
  for (const arg of validStringsForOffsetUseIgnore) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
}
const validStringsForOffsetPreferReject = ["2021-05-06T11:00+02:30[+02:30]"];
const invalidStringsForOffsetPreferReject = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["reject","ignore"]) {
  for (const arg of validStringsForOffsetPreferReject) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
  for (const arg of invalidStringsForOffsetPreferReject) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), `bad ${offset} ${arg}`);
  }
}
const invalidStrings = ["+275761-06-15T12:00Z[UTC]"];
for (const offset of ["prefer","use"]) {
  for (const arg of invalidStrings) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), "max");
  }
}"# = some false := by kernel_rfl

theorem freeName : checked r#"const validStringsForOffsetUseIgnore = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["ignore","use"]) {
  for (const arg of validStringsForOffsetUseIgnore) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
}
const validStringsForOffsetPreferReject = ["2021-05-06T11:00+02:30[+02:30]"];
const invalidStringsForOffsetPreferReject = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["reject","prefer"]) {
  for (const arg of validStringsForOffsetPreferReject) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
  for (const arg of invalidStringsForOffsetPreferReject) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), `bad ${offset} ${descr}`);
  }
}
const invalidStrings = ["+275761-06-15T12:00Z[UTC]"];
for (const offset of ["prefer","use"]) {
  for (const arg of invalidStrings) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), "max");
  }
}"# = none := by kernel_rfl

theorem unknownMode : checked r#"const validStringsForOffsetUseIgnore = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["ignore","invalid"]) {
  for (const arg of validStringsForOffsetUseIgnore) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
}
const validStringsForOffsetPreferReject = ["2021-05-06T11:00+02:30[+02:30]"];
const invalidStringsForOffsetPreferReject = ["-271821-04-19T21:30-02:30[-02:30]"];
for (const offset of ["reject","prefer"]) {
  for (const arg of validStringsForOffsetPreferReject) {
    Temporal.ZonedDateTime.from(arg, {offset});
  }
  for (const arg of invalidStringsForOffsetPreferReject) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), `bad ${offset} ${arg}`);
  }
}
const invalidStrings = ["+275761-06-15T12:00Z[UTC]"];
for (const offset of ["prefer","use"]) {
  for (const arg of invalidStrings) {
    assert.throws(RangeError, () => Temporal.ZonedDateTime.from(arg, {offset}), "max");
  }
}"# = some false := by kernel_rfl

end JsProof.Test262.TemporalWall.Controls

#print axioms JsProof.Test262.TemporalWall.Usable.preserved
#print axioms JsProof.Test262.TemporalWall.build
#print axioms JsProof.Test262.TemporalWall.each
#print axioms JsProof.Test262.TemporalWall.phase
#print axioms JsProof.Test262.TemporalWall.run
#print axioms JsProof.Test262.TemporalWall.verified
#print axioms JsProof.Test262.TemporalWall.realized
#print axioms JsProof.Test262.TemporalWall.pass
#print axioms JsProof.Test262.TemporalWall.Controls.accepted
#print axioms JsProof.Test262.TemporalWall.Controls.earlyReject
#print axioms JsProof.Test262.TemporalWall.Controls.missedError
#print axioms JsProof.Test262.TemporalWall.Controls.freeName
#print axioms JsProof.Test262.TemporalWall.Controls.unknownMode
