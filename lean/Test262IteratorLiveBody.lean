import Test262IteratorAdapt

/-! Methods of the object wrapped by Iterator.from. The only admitted
writes succeed by the ordinary [[Set]] rules. Body assertions read
the arguments object's length. The unbound replacement arrow for
return raises a fresh Error. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLive
open Objects Values
open IteratorTrace (Memory Cell Response root stuck allocate)
open IteratorClosure (closedKey on)
open IteratorPlan (staticRead static_get)
open IteratorFrom (ObjectResult result)
open GeneratorMeta (V guarded)
open ArrayCallback (argumentRecord argument_length indexValue)

inductive Reply where
  | plain (out : ObjectResult)
  | parameter (done : Bool) (fallback : Datum)
  | branch (yes no : ObjectResult)
  | raise
  | captured (v : V)
  deriving Repr, Lean.ToExpr

structure Body where
  answer : Reply
  arity : Option Nat := none
  close : Option Bool := none
  deriving Repr, Lean.ToExpr

def arityOK (args : List V) : Option Nat → Bool
  | none => true
  | some n =>
    match (argumentRecord root args).own Assign.lengthKey with
    | some (.data length ..) => Properties.same length (indexValue n)
    | _ => false

theorem arguments_length {args n} (ok : arityOK args (some n) = true) :
    indexValue args.length = indexValue n := by
  rw [arityOK,argument_length] at ok
  exact (Properties.same_iff _ _).mp ok

def write (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option Memory := do
  let (.normal true,t) ← Objects.set IteratorTrace.call h i k v (.object i) h.nodes.length | none
  return t

theorem written {h i k v t} (ok : write h i k v = some t) :
    Objects.Set IteratorTrace.call h i k v (.object i) h.nodes.length (.normal true,t) := by
  obtain ⟨⟨exit,u⟩,put,rest⟩ := Assign.bind_some_iff.mp ok
  cases exit with
  | normal b =>
    cases b with
    | false => cases rest
    | true => cases rest; exact set_iff.mpr put
  | _ => cases rest

def parameter (args : List V) (fallback : Datum) :=
  match args with
  | [] | .primitive .undef :: _ => Objects.Value.primitive fallback
  | x :: _ => x

def answer (i : ObjectId) (h : Memory) (args : List V) : Reply → Option Response
  | .plain out => some (allocate h (result out))
  | .parameter done fallback => do
    let .primitive v := parameter args fallback | none
    return allocate h (result ⟨done,v⟩)
  | .branch yes no => do
    let (.normal b,t) ← Objects.get IteratorTrace.call h i closedKey (.object i) h.nodes.length | none
    return allocate t (result (if Properties.truthy b then yes else no))
  | .raise => some (IteratorTrace.raise h "Error")
  | .captured v => some (.normal v,h)

def update (i : ObjectId) (h : Memory) : Option Bool → Option Memory
  | none => some h
  | some b => write h i closedKey (on b)

def invoke (i : ObjectId) (body : Body) (self : V) (args : List V)
    (h : Memory) : Option Response := do
  guard (decide (self = .object i))
  guard (arityOK args body.arity)
  let t ← update i h body.close
  answer i t args body.answer

def Effect (i : ObjectId) (h t : Memory) : Option Bool → Prop
  | none => h = t
  | some b => Objects.Set IteratorTrace.call h i closedKey (on b) (.object i) h.nodes.length
      (.normal true,t)

theorem invoked {i body self args h out} (ok : invoke i body self args h = some out) :
    self = .object i ∧ arityOK args body.arity = true ∧
    ∃ t, Effect i h t body.close ∧ answer i t args body.answer = some out := by
  obtain ⟨_,who,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,count,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,wrote,returned⟩ := Assign.bind_some_iff.mp rest
  refine ⟨of_decide_eq_true (guarded who),guarded count,t,?_,returned⟩
  cases tag : body.close <;> rw [tag] at wrote
  · cases wrote; rfl
  · exact written wrote

end JsProof.Test262.IteratorLive
