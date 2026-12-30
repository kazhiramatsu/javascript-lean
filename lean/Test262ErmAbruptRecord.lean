import Test262ErmFailure
import Test262UsingRunSelect

/-!
Acquire the method through ordinary lookup. Retain the disposal hint independently of the selected symbol.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAbrupt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)

abbrev lex := ErmLocal.lex

/-- The source of a disposer. A synchronously thrown error and an
    immediate rejection from an async function have distinct timing. -/
inductive Body where
  | result (n : Nat)
  | raise (message : Text)
  | afterZero (message : Text)
  | named (async : Bool) (name : String)
  deriving Repr, Lean.ToExpr

def Body.code : Body → ResourceEffect.Code
  | .result n => ⟨false,.result (num n)⟩
  | .raise _ => ⟨false,.fail none⟩
  | .afterZero _ => ⟨true,.fail none⟩
  | .named a n => ⟨a,.fail (some n)⟩

structure Decl where
  hint : Family
  value : Nat
  member : Family
  body : Body
  deriving Repr, Lean.ToExpr

def Decl.literal (d : Decl) : ResourceEffect.Literal :=
  ⟨some ("value",num d.value),[.method d.member d.body.code]⟩

structure Entry where
  source : Decl
  ticket : Ticket

/-- Look up and store the dispose method before initializing the
    lexical cell. The async fallback decision comes from the heap. -/
def bind (f : Frame) (name : String) (d : Decl) : Option (Entry × Frame) := do
  let (.object i,t) ← ResourceEffect.literal f d.literal | none
  let (item,h) ← UsingRun.capture (hooks t.env) d.hint i t.heap
  let u ← ResourceEffect.assign {t with heap := h} name (.object i)
  return (⟨d,item⟩,u)

structure Bound (f : Frame) (name : String) (d : Decl) (entry : Entry) (u : Frame) : Prop where
  source : entry.source = d
  registration : ∃ i t h, ResourceEffect.literal f d.literal = some (.object i,t) ∧
    UsingRun.Captured (hooks t.env) d.hint i t.heap entry.ticket h ∧ entry.ticket.receiver = i ∧
    Resources.select (hooks t.env) d.hint (.object i) t.heap =
      some (.normal (some entry.ticket.entry),h) ∧
    ResourceEffect.assign {t with heap := h} name (.object i) = some u

theorem bound {f name d entry u} (ok : bind f name d = some (entry,u)) :
    Bound f name d entry u := by
  obtain ⟨⟨v,t⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  cases v <;> try cases rest; done
  obtain ⟨⟨item,h⟩,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,assign,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  have chosen := UsingRun.captured found
  exact ⟨rfl,_,t,h,init,chosen,chosen.selection.1,chosen.selection.2,assign⟩

def noMethod (f : Frame) (n : Nat) : Option World := do
  let (.object i,u) ← ResourceEffect.literal f ⟨some ("value",num n),[]⟩ | none
  let (.typeError,t) ← Resources.select (hooks u.env) .async (.object i) u.heap | none
  some t

theorem missing {f n t} (ok : noMethod f n = some t) :
    ∃ i u, ResourceEffect.literal f ⟨some ("value",num n),[]⟩ = some (.object i,u) ∧
      Resources.select (hooks u.env) .async (.object i) u.heap = some (.typeError,t) := by
  rw [noMethod] at ok
  cases init : ResourceEffect.literal f ⟨some ("value",num n),[]⟩ with
  | none => rw [init] at ok; cases ok
  | some pair =>
    obtain ⟨v,u⟩ := pair
    simp only [init,Option.bind_eq_bind,Option.bind_some] at ok
    cases v <;> try cases ok; done
    obtain ⟨⟨a,h⟩,lost,last⟩ := Assign.bind_some_iff.mp ok
    cases a <;> cases last
    exact ⟨_,u,rfl,lost⟩

def capturedCode (env : Env) (h : World) (x : Entry) : Option ResourceEffect.Code := do
  let f ← callback env h x.ticket.call.fn
  guard (x.ticket.call.thisArg = .object x.ticket.receiver)
  guard (x.ticket.call.args = [])
  some f

/-- A number return and primitive or object throws. The delayed form
    is resumed separately after the promise for zero has fulfilled. -/
def invoke (env : Env) (h : World) (x : Entry) : Option (Saved × World) := do
  match ← capturedCode env h x,x.source.body with
  | ⟨false,.result v⟩,.result n =>
    guard (v = num n)
    pure (.ok v,h)
  | ⟨false,.fail none⟩,.raise msg =>
    let (i,t) ← ErmFailure.create h msg
    pure (.error (.object i),t)
  | ⟨a,.fail (some name)⟩,.named b expected =>
    guard (a = b ∧ name = expected)
    pure (.error (← ResourceEffect.lookup env h name),h)
  | _,_ => none

def inline (env : Env) (c : Saved) (h : World) (x : Entry) : Option (Saved × World) := do
  guard (x.source.body.code.async = false)
  guard (x.ticket.wrapped = false)
  let (r,t) ← invoke env h x
  match x.source.hint,r with
  | .async,.ok _ => none
  | _,_ => some (Resources.combine 39 c (r,t))

end JsProof.Test262.ErmAbrupt
