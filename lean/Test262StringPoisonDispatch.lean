import Test262StringPoisonLiteral

/-! The projected Function.prototype.call sends a single object identity
as both receiver and replacement. Every admitted assertion witnesses
a protocol error before the fallback. Each outcome retains the heap and
the exact two getter counters, including on a thrown value. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringPoison
open Objects
open StringScripts (World Expected)

def request (receiver pattern : ObjectId) : Strings.Protocol.Input :=
  ⟨.replaceAll,.object receiver,.object pattern,.object receiver⟩

theorem actuals (p i : ObjectId) :
    (request p i).actuals = [.object p,.object p] := rfl

theorem symbol_error {h t u : World} {s : Frame}
    (matchTest : (ops s).strings.isRegExp h (.object i) = some (.normal true,t))
    (flags : (ops s).strings.conversion.get t i Strings.Protocol.flags =
      some (.normal (.symbol k),u)) (p : ObjectId) :
    Strings.Protocol.Executed .es2025 (ops s) (request p i) h (.typeError,u) := by
  apply Strings.Protocol.run_iff.mp
  rw [Strings.Protocol.flags_first (a:=request p i) (i:=i) rfl rfl rfl matchTest,flags]
  rfl

theorem getter_error {s : Frame}
    (matchTest : (ops s).strings.isRegExp s.heap (.object i) = some (.normal true,t))
    (flags : RegExpFlags.Accessed (StringFlags.getter s.realm.scope) StringFlags.accessor
       3 t i Strings.Protocol.flags (.throwValue e,u)) (p : ObjectId) :
    Strings.Protocol.Executed .es2025 (ops s) (request p i) s.heap (.throwValue e,u) :=
  Strings.Protocol.run_iff.mp
    (Strings.Protocol.flags_throw (a:=request p i) (i:=i) rfl rfl rfl matchTest
      (RegExpFlags.access_iff.mpr flags) _)

def invoke (s : Frame) (name : String) (error : Expected) : Option Frame := do
  let p ← s.poison
  let i ← s.ref name
  let out ← Strings.Protocol.run .es2025 (ops s) (request p i) s.heap
  let t := s.put out.2
  if monitor s && monitor t && StringFlags.observe out error &&
      decide (t.heap.extra.count "called" ≤ 9007199254740991) then return t else none

def Invoked (s : Frame) (name : String) (error : Expected) (t : Frame) :=
  Protected s ∧ Protected t ∧ t.heap.extra.count "called" ≤ 9007199254740991 ∧
    ∃ p i out, s.poison = some p ∧ s.ref name = some i ∧
      Strings.Protocol.Executed .es2025 (ops s) (request p i) s.heap out ∧
      StringFlags.Observed out error ∧ t = s.put out.2

theorem invoked (ok : invoke s name error = some t) : Invoked s name error t := by
  obtain ⟨p,recv,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,subject,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨out,ran,finish⟩ := Assign.bind_some_iff.mp rest
  dsimp only at finish
  split at finish
  next yes =>
    cases finish
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := yes
    exact ⟨protected_final a,protected_final b,of_decide_eq_true d,p,i,out,
      recv,subject,Strings.Protocol.run_iff.mp ran,StringFlags.observed c,rfl⟩
  next => cases finish

theorem Invoked.protected (hit : Invoked s name error t) :
    s.heap.extra.count "poisoned" = 0 ∧ t.heap.extra.count "poisoned" = 0 :=
  ⟨hit.1.1,hit.2.1.1⟩

end JsProof.Test262.StringPoison
