import Test262IteratorEagerCalls

/-! Each assertion owns a fresh dense array iterator. The input
sequence is fixed by the literal. Only values yielded by the shared
stream model reach the callback. All observations use its final heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorEager
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell data)
open IteratorPlan (Method static_get)
open IteratorStream (create created listProto)
open IteratorInputs (callback dispatch Dispatched intrinsicAt)

structure Exercise where
  items : List Nat
  method : Method
  body : FunctionBody
  seed : Option Datum
  expected : Datum
  log : Option (Text × Text)
  deriving Repr, Lean.ToExpr

def Exercise.input (q : Exercise) := q.items.map (fun x => Datum.number (.ofNat x))

def checkLog (h : Memory) : Option (Text × Text) → Bool
  | none => true
  | some (separator,text) => decide (join h separator = some text)

def Logged (h : Memory) : Option (Text × Text) → Prop
  | none => True
  | some (s,text) =>
    ∃ vs, words h = some vs ∧ ArrayJoin.render s 0 [] vs = text ∧
      text.length ≤ 9007199254740991

theorem logged {h l} (ok : checkLog h l = true) : Logged h l := by
  cases l with
  | none => trivial
  | some p => cases p; exact joined (of_decide_eq_true ok)

def run (h : Memory) (q : Exercise) : Option Memory := do
  let (.object i,s) := create h listProto q.input | none
  guard (intrinsicAt s i q.method)
  let (.normal actual,t) ← dispatch (context q.body) (q.items.length+1) q.method s (.object i)
      (.object callback) (q.seed.map Objects.Value.primitive) | none
  guard (!(data t).invalid)
  guard (Properties.same actual (.primitive q.expected))
  guard (checkLog t q.log)
  return t

def Executed (h : Memory) (q : Exercise) (t : Memory) :=
  ∃ i s, create h listProto q.input = (.object i,s) ∧ h.node i = none ∧
    s.node i = some {prototype := some listProto} ∧
    (data s).sequences.lookup i = some q.input ∧
    Get (call q.body) s i (key q.method.label) (.object i) s.nodes.length
      (.normal (.object q.method.id),s) ∧
    Dispatched (context q.body) (q.items.length+1) q.method s (.object i)
      (.object callback) (q.seed.map Objects.Value.primitive) (.normal (.primitive q.expected),t) ∧
    (data t).invalid = false ∧ Logged t q.log

theorem executed {h q t} (ok : run h q = some t) : Executed h q t := by
  unfold run at ok
  cases fresh : create h listProto q.input with
  | mk self s =>
    rw [fresh] at ok
    obtain ⟨i,rfl,missing,node,sequence⟩ := created fresh
    obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,z⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | normal actual =>
      obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,expected,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,trace,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      have same := (Properties.same_iff _ _).mp (guarded expected)
      cases same
      have clean := guarded valid
      rw [Bool.not_eq_true'] at clean
      exact ⟨i,s,fresh,missing,node,sequence,static_get (of_decide_eq_true (guarded found)) _,
        IteratorInputs.dispatched called,clean,logged (guarded trace)⟩
    | _ => cases rest

def execute (h : Memory) : List Exercise → Option Memory
  | [] => some h
  | q :: rest => (run h q).bind (fun t => execute t rest)

inductive Steps : Memory → List Exercise → Memory → Prop where
  | nil : Steps h [] h
  | cons : Executed h q t → Steps t qs u → Steps h (q :: qs) u

theorem steps {h qs u} (ok : execute h qs = some u) : Steps h qs u := by
  induction qs generalizing h with
  | nil => cases ok;exact .nil
  | cons q qs ih =>
    obtain ⟨t,called,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (executed called) (ih rest)

abbrev Program := List Exercise
def check (p : Program) := (execute IteratorInputs.start p).isSome
def Verified (p : Program) := ∃ t, Steps IteratorInputs.start p t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases done : execute IteratorInputs.start p with
  | none => rw [done] at ok;cases ok
  | some t => exact ⟨t,steps done⟩

end JsProof.Test262.IteratorEager
