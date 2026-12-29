import Test262IteratorConsumerSource

/-! TypeError is accepted only at the consuming operation. A failed
constructor, an invalid setup, a failed map call and a failed
assertion are not interchangeable with a failing iterator step. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorConsumer
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response data required)
open IteratorInputs (Atom State demand callback)
open Iteration.Guard (Context Entered enter)
open IteratorPlan (static_get)

def mapper : V := .object callback

def reduce (c : Context Cell) (r : Receiver) : Option Response := do
  guard (IteratorInputs.intrinsicAt r.heap r.id .reduce)
  let (.normal (k,record),h) ← enter c .fixed (required .reduce) r.heap mapper (.object r.id) | none
  let z ← IteratorInputs.resume c.hooks .reduce mapper none 4 (.normal (k,record),h)
  guard (!(data z.2).invalid)
  return z

def Reduced (c : Context Cell) (r : Receiver) (out : Response) :=
  Get c.hooks.call r.heap r.id (GeneratorMeta.key "reduce") (.object r.id) r.heap.nodes.length
    (.normal (.object IteratorPlan.Method.reduce.id),r.heap) ∧
  (∃ k record h,
    Entered c .fixed (required .reduce) r.heap mapper (.object r.id) (.normal (k,record),h) ∧
    IteratorInputs.Resumed c.hooks .reduce mapper none 4 (.normal (k,record),h) out) ∧
  (data out.2).invalid = false

theorem reduced {c r out} (ok : reduce c r = some out) : Reduced c r out := by
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨exit,h⟩,prepared,rest⟩ := Assign.bind_some_iff.mp rest
  cases exit with
  | normal pair =>
    obtain ⟨k,record⟩ := pair
    obtain ⟨z,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,clean,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨static_get (of_decide_eq_true (guarded hit)) _,
      ⟨k,record,h,Iteration.Guard.enter_iff.mp prepared,IteratorInputs.resumed ran⟩,
      IteratorTrace.false_of_guard clean⟩
  | _ => cases rest

def consume (c : Context Cell) (r : Receiver) : Option ObjectId → Option Response
  | some _ => reduce c r
  | none => do
    let (j,t) ← beginHelper c .map r.heap r.id mapper
    resume c.hooks t j .next []

def Consumed (c : Context Cell) (r : Receiver) (cls : Option ObjectId) (out : Response) :=
  match cls with
  | some _ => Reduced c r out
  | none => ∃ j t, Began c .map r.heap r.id mapper j t ∧ Resumed c.hooks t j .next out

theorem consumed {c r cls out} (ok : consume c r cls = some out) :
    Consumed c r cls out := by
  cases cls with
  | some _ => exact reduced ok
  | none =>
    rw [consume] at ok
    obtain ⟨⟨j,t⟩,created,ran⟩ := Assign.bind_some_iff.mp ok
    exact ⟨j,t,began created,resumed ran⟩

structure Attempt where
  input : Atom
  typeError : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  mode : Mode
  body : List Attempt
  deriving Repr, Lean.ToExpr

def run (cls : Option ObjectId) (s : State) : List Attempt → Option State
  | [] => some s
  | a :: rest => do
    let (.normal v,t) ← demand s a.input | none
    let r ← build t.heap v cls
    let (.typeError,u) ← consume (context v r cls) r cls | none
    guard a.typeError
    run cls {t with heap := u} rest

inductive Steps (cls : Option ObjectId) : State → List Attempt → State → Prop where
  | nil : Steps cls s [] s
  | cons : demand s a.input = some (.normal v,t) → Built t.heap v cls r →
      Consumed (context v r cls) r cls (.typeError,u) → a.typeError = true →
      Steps cls {t with heap := u} rest z → Steps cls s (a::rest) z

theorem steps {cls s body z} (ok : run cls s body = some z) : Steps cls s body z := by
  induction body generalizing s with
  | nil => cases ok; exact .nil
  | cons a rest ih =>
    obtain ⟨⟨exit,t⟩,value,tail⟩ := Assign.bind_some_iff.mp ok
    cases exit with
    | normal v =>
      obtain ⟨r,made,more⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨⟨reply,u⟩,ran,tail⟩ := Assign.bind_some_iff.mp more
      cases reply with
      | typeError =>
        obtain ⟨_,checked,more⟩ := Assign.bind_some_iff.mp tail
        exact .cons value (built made) (consumed ran) (guarded checked) (ih more)
      | _ => cases tail
    | _ => cases tail

def check (p : Program) :=
  ((start p.mode).bind (fun z => run z.1 ⟨z.2,none,[]⟩ p.body)).isSome

def Verified (p : Program) :=
  ∃ cls h s, Started p.mode cls h ∧ Steps cls ⟨h,none,[]⟩ p.body s

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases first : start p.mode with
  | none => rw [first] at ok; cases ok
  | some z =>
    obtain ⟨cls,h⟩ := z
    cases result : run cls ⟨h,none,[]⟩ p.body with
    | none => rw [first,Option.bind_some] at ok; dsimp at ok; rw [result] at ok; cases ok
    | some s => exact ⟨cls,h,s,started first,steps result⟩

end JsProof.Test262.IteratorConsumer
