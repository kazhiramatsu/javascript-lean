import Test262RegExpBufferTable

/-! A local RegExp is explicitly reset before each test call. Reuse
the exact receiver and the heap following the previous observation.
The binding is overwritten before a distinct literal is reused. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpBufferStart
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (holder index Pristine Frame Created Built recognized recognize)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCursor (Method)
open RegExpTemplate (path text initial site)
open StringFlags (prototype)
open StringMatchIterator (builtinExec)

structure Attempt where
  position : Nat
  subject : Text
  truth : Bool
  message : Text
  deriving DecidableEq, Repr, Lean.ToExpr

def allows (r : Attempt) :=
  decide (r.position ≤ 2^53 ∧ r.message.length ≤ 9007199254740991)

def answer (p : Rule) (r : Attempt) :=
  RegExpBufferCall.verify p r.subject r.position (.found r.truth)

def checks (p : Rule) (r : Attempt) := allows r && (answer p r).isSome

abbrev libraryAt (i : ObjectId) (p : Rule) :=
  RegExpBuffer.dispatch ops (RegExpBufferCall.slots i p) builtinExec

inductive Attempts (p : Rule) (i : ObjectId) : World → List Attempt → World → Prop where
  | stop : Attempts p i h [] h
  | next : allows r = true →
      Set ops.setter h i RegExpExec.lastKey (index r.position) (.object i) ops.fuel
        (.normal true,u) →
      (Method.test.lookup i).Read u →
      RegExpUnit.test (libraryAt i p) u (.object i) (text r.subject) =
        some (.normal r.truth,t) →
      Attempts p i t rs v → Attempts p i h (r :: rs) v

theorem test_value {a t b} (ok : RegExpBufferCall.Observed t a (.found b)) :
    a.isSome = b := by cases ok;rfl

theorem attempts {p i rs n} {h : World} (old : h.node i = some (holder n))
    (clean : Pristine h) (apart : prototype ≠ i) (ok : rs.all (checks p) = true) :
    ∃ t, Attempts p i h rs t := by
  induction rs generalizing n h with
  | nil => exact ⟨h,.stop⟩
  | cons r rs ih =>
    obtain ⟨seen,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨safe,hit⟩ := Bool.and_eq_true_iff.mp seen
    cases result : answer p r with
    | none => rw [result] at hit;cases hit
    | some m =>
      let z := holder r.position
      have set := RegExpBufferCall.write old r.position
      have wrote : Pristine (h.setNode i z) := (h.node_setNode_other apart _).trans clean
      have ran := RegExpBufferCall.invoked (RegExpBufferCall.called result)
        (Heap.node_setNode old z) wrote
      obtain ⟨read,_,a,t,_,sent,node,same,view⟩ := ran
      have exactly : a.isSome = r.truth := test_value view
      rw [exactly] at sent
      obtain ⟨v,tail⟩ := ih node (RegExpBufferCall.preserved same wrote apart) rest
      exact ⟨v,.next safe set read sent tail⟩

structure Pattern where
  source : Text
  flags : Text
  deriving Lean.ToExpr, Repr, DecidableEq

def Pattern.decode (r : Pattern) : Option Rule := do
  let p ← recognize r.source r.flags
  if p.body.first = some .start then some p else none

def Ready (r : Pattern) (p : Rule) :=
  Built r.source r.flags p ∧ p.body.first = some .start

theorem ready {r : Pattern} {p} (ok : r.decode = some p) : Ready r p := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next family => cases rest;exact ⟨recognized read,family⟩
  next => cases rest

def series (r : Pattern) (rs : List Attempt) := (r.decode.map fun p => rs.all (checks p)).getD false

def Series (r : Pattern) (rs : List Attempt) :=
  ∃ p t, Ready r p ∧ RegExpMatch.Resolved initial (path true) ∧
    Created initial r.source r.flags p initial.nodes.length (initial.allocate (holder 0)).2 ∧
    Attempts p initial.nodes.length (initial.allocate (holder 0)).2 rs t

theorem played {r rs} (ok : series r rs = true) : Series r rs := by
  unfold series at ok
  cases code : r.decode with
  | none => rw [code] at ok;cases ok
  | some p =>
    rw [code] at ok
    have known := ready code
    obtain ⟨read,made⟩ := RegExpBufferCall.primitive known.1 true
    obtain ⟨clean,apart⟩ := RegExpBufferCall.fresh_proto
    obtain ⟨t,done⟩ := attempts (p := p) (rs := rs) made.object clean apart ok
    exact ⟨p,t,known,read,made,done⟩

end JsProof.Test262.RegExpBufferStart
