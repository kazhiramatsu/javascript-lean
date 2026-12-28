import Test262IteratorResizeReadByte

/-!
TestIterationAndResize stores the new observation before testing
the resize index. A failed next bypasses all subsequent helper
assertions. A success must reach a normal exhaustion, never fuel zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead Witness View)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion observed load)
open TypedArrayResize (format)


structure Change where
  after : Nat
  size : Nat
  deriving Repr, Lean.ToExpr

structure Plan where
  region : Region
  kind : Kind
  change : Option Change
  deriving Repr, Lean.ToExpr

structure State where
  memory : Buffer
  rev : List Row := []
  resized : Bool := false

def State.index (s : State) := s.rev.length

def State.push (s : State) (v : Row) : State := {s with rev := v :: s.rev}

def State.due (s : State) (p : Plan) : Option Nat := do
  let c ← p.change
  guard (!s.resized && decide (s.index = c.after))
  return c.size

def State.applyResize (s : State) (n : Nat) : State :=
  {s with resized := true,memory := s.memory.after n}

def update (s : State) (p : Plan) : Option State :=
  match s.due p with
  | none => some s
  | some n => if n ≤ 8 then some (s.applyResize n) else none

inductive Exit where
  | typeError | complete
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Final := Exit × State

def collect (p : Plan) : Nat → State → Option Final
  | 0,_ => none
  | fuel+1,s =>
    match pull s.memory p.region s.index p.kind with
    | .typeError => some (.typeError,s)
    | .done => some (.complete,s)
    | .yield v => do collect p fuel (← update (s.push v) p)

inductive Transfer (e : Element) (p : Plan) (s : State) (b : Block) : State → Block → Prop
  | keep (skip : s.due p = none) : Transfer e p s b s b
  | change (due : s.due p = some n)
      (step : Resizable.Resize 0 b (n*e.bytes) true (true,c)) :
      Transfer e p s b (s.applyResize n) c

inductive Trace (e : Element) (le : Bool) (p : Plan) :
    State → Block → Level → Final → Block → Prop
  | failed (cursor : (w : Level) = here w.heap p.kind s.index)
      (fault : request p.region e le b w = some .typeError) :
      Trace e le p s b w (.typeError,s) b
  | ended (cursor : (w : Level) = here w.heap p.kind s.index)
      (done : request p.region e le b w = some (.normal (Indexed.finish layout (Indexed.stopped w)))) :
      Trace e le p s b w (.complete,s) b
  | next (cursor : (w : Level) = here w.heap p.kind s.index)
      (read : Produced p.region e le b w x out)
      (body : Transfer e p (s.push x) b t c)
      (more : Trace e le p t c out.2 z last) : Trace e le p s b w z last

variable {e : Element} {le : Bool} {p : Plan} {s t : State} {b : Block} {z : Final}

theorem updated (image : Image e le s.memory b) (checked : update s p = some t) :
    ∃ c, Transfer e p s b t c ∧ Image e le t.memory c ∧ t.index = s.index := by
  rw [update] at checked
  cases due : s.due p <;> rw [due] at checked
  case none => cases checked;exact ⟨_,.keep due,image,rfl⟩
  case some n =>
    dsimp only at checked
    split at checked
    next small =>
      cases checked
      obtain ⟨_,resize,live⟩ := image.change small
      exact ⟨_,.change due resize,live,rfl⟩
    · cases checked

theorem trace {fuel : Nat} (image : Image e le s.memory b)
    (ok : collect p fuel s = some z) (h : HeapState) :
    ∃ c, Trace e le p s b (here h p.kind s.index) z c ∧ Image e le z.2.memory c := by
  induction fuel generalizing s b h with
  | zero => cases ok
  | succ fuel ih =>
    rw [collect] at ok
    cases next : pull s.memory p.region s.index p.kind <;> rw [next] at ok
    case typeError =>
      cases ok
      exact ⟨_,.failed rfl (rejected image next h),image⟩
    case done =>
      cases ok
      exact ⟨_,.ended rfl (exhausted image next h),image⟩
    case yield v =>
      obtain ⟨out,item⟩ := yielded image next h
      obtain ⟨t,changed,done⟩ := unpack ok
      obtain ⟨_,move,live,eq⟩ := updated (s:=s.push v) image changed
      obtain ⟨_,later,last⟩ := ih live done out.2.heap
      have continued : out.2 = here out.2.heap p.kind t.index := by rw [eq];exact item.position
      rw [← continued] at later
      exact ⟨_,.next rfl item move later,last⟩

/-- At most eight live elements and one terminal request are admitted. -/
def run (p : Plan) (s : Buffer) := collect p 9 {memory:=s}

theorem execution {mem : Buffer} (image : Image e le mem b)
    (ok : run p mem = some z) :
    IteratorIndexed.invoke heap true owner (method p.kind) = some (iterator p.kind) ∧
    ∃ c, Trace e le p {memory:=mem} b (iterator p.kind).active z c ∧
      Image e le z.2.memory c :=
  ⟨(borrowed _).1, trace (s:={memory:=mem}) image ok (iterator p.kind).active.heap⟩
end JsProof.Test262.IteratorResize
