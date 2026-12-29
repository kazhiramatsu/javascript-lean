import Test262ThisAccessorInherited

/-!
The complete receiver trace distinguishes strict identity, typeof and the primitive conversion triggered by loose equality. Each subsequent numeric getter uses the heap returned by the previous one. There are no user-controlled valueOf or symbol properties in these Scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

inductive Compare where
  | byType | strict (other : Nat) | loose (other : Nat)
  deriving Lean.ToExpr

inductive Expected where
  | flag (b : Bool) | text (s : Text)
  deriving Lean.ToExpr

def Expected.value : Expected → V
  | .flag b => GeneratorMeta.flag b
  | .text s => .primitive (.text s)

structure Query where
  index : Nat
  operator : Compare
  expected : Expected
  deriving Lean.ToExpr

/-- For these fresh Number wrappers, @@toPrimitive is absent and
Number.prototype.valueOf is the first candidate in OrdinaryToPrimitive. -/
def toNumber (h : World) (v : V) : Option V := do
  match v with
  | .primitive (.number _) => pure v
  | .object i => do
    let .primitive .undef ← ObjectBox.read h i (.symbol 0) | none
    let (.primitive (.number n),_) ← ObjectBox.valueOf h v | none
    pure (.primitive (.number n))
  | _ => none

def inspect (a : Access) : Compare → Option V
  | .byType => some (ObjectBox.typeof a.after a.received)
  | .strict n => some (flag (ObjectBox.strict a.received (num n)))
  | .loose n => do
    pure (flag (ObjectBox.strict (← toNumber a.after a.received) (num n)))

def numeric (fn : ObjectId) (mode : Bool) (h : World) (q : Query) : Option World := do
  let a ← retrieve fn h mode (num q.index)
  let result ← inspect a q.operator
  guard (Properties.same result q.expected.value)
  pure a.after

def Numeric (fn : ObjectId) (mode : Bool) (h : World) (q : Query) (t : World) :=
  ∃ a, ReadNumber fn h mode (num q.index) a ∧ inspect a q.operator = some q.expected.value ∧
    a.after = t

theorem numeric_iff : numeric fn mode h q = some t ↔ Numeric fn mode h q t := by
  constructor
  · intro ok
    obtain ⟨a,r,ok⟩ := unpack ok
    obtain ⟨result,y,ok⟩ := unpack ok
    obtain ⟨_,g,done⟩ := unpack ok
    have eq := (Properties.same_iff ..).mp (GeneratorMeta.guarded g)
    exact ⟨a,retrieve_iff.mp r,y.trans (congrArg some eq),Option.some.inj done⟩
  · rintro ⟨a,read,inspect,rfl⟩
    have same := (Properties.same_iff q.expected.value q.expected.value).mpr rfl
    exact repack (retrieve_iff.mpr read) (repack inspect (repack (show
      (guard (Properties.same q.expected.value q.expected.value) : Option Unit) =
        some () by rw [same];rfl) rfl))

theorem Numeric.exact_receiver (ok : Numeric fn mode h q t) :
    ∃ a : Access, (∀ fallback, Objects.Get (handler fallback mode fn .read) a.lookupHeap
      a.base (key "x") (num q.index) 3 (.normal a.received,t)) ∧
      (mode = true → a.received = num q.index ∧ t = a.lookupHeap) ∧
      (mode = false → ∃ j, a.received = .object j ∧ j ≠ a.base ∧
        t.extra = ObjectBox.remember a.lookupHeap.extra j (num q.index)) ∧
      inspect a q.operator = some q.expected.value := by
  obtain ⟨a,read,test,rfl⟩ := ok
  refine ⟨a,read.get,?_,?_,test⟩
  · rintro rfl
    exact read.strict_frame
  · rintro rfl
    obtain ⟨i,_,eq,ne,_,_,_,_,saved⟩ := read.second_box rfl
    exact ⟨i,eq,ne,saved⟩

def sequence (fn : ObjectId) (mode : Bool) (h : World) : List Query → Option World
  | [] => some h
  | q::qs => do sequence fn mode (← numeric fn mode h q) qs

inductive Operations (fn : ObjectId) (mode : Bool) :
    World → List Query → World → Prop
  | done : Operations fn mode h [] h
  | next : Numeric fn mode h q u → Operations fn mode u qs t →
      Operations fn mode h (q::qs) t

theorem sequence_iff : sequence fn mode h qs = some t ↔ Operations fn mode h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,next⟩ := unpack ok
      exact .next (numeric_iff.mp first) (ih.mp next)
    · rintro (_|⟨first,next⟩)
      exact repack (numeric_iff.mpr first) (ih.mpr next)

end JsProof.Test262.ThisAccessor
