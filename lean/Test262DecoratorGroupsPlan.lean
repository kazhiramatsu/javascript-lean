import Test262DecoratorGroupsSteps
import Test262DecoratorGroupsAccess

/-!
Class decorator expressions run before class construction. The inner
class runs only after static method initialization. Element expressions
use source order, but the application order groups static methods,
instance methods, static fields and instance fields separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

inductive Deferred where
  | none | field | accessors (actions : List Accessor)
  deriving Repr

structure Frame where
  outer : Class
  asVar : Bool := false
  localClass : Option (Bool × Class) := none
  pending : Deferred := .none
  batches : List Batch := []
  deriving Repr

def classFrame (k : Class) (expr : Bool) (ds : List Saved) : Frame :=
  { outer := k, asVar := expr, batches := [⟨.constructor k,ds⟩] }

def localFrame (k localK : Class) (expr : Bool) (ds : List Saved) : Frame :=
  { outer := k, localClass := some (expr,localK), batches := [⟨.constructor localK,ds⟩] }

def methods (k : Class) (i s : ObjectId) (a b c d : List Saved) : Frame :=
  { outer := k, pending := .field,
    batches := [⟨.method true s,b⟩,⟨.method false i,a⟩,⟨.field true,d⟩,⟨.field false,c⟩] }

def autoFrame (k : Class) (expr : Bool) (actions : List Accessor) : Frame :=
  { outer := k, asVar := expr, pending := .accessors actions }

def methodObject := functionObject [109,101,116,104,111,100] 0

def prepareElements (w : World) (k : Class) (a b c d : ListAt) : Option (Frame × World) := do
  let (ia,v) ← evaluate w a
  let (i,t) := v.allocate methodObject
  let (sb,u) ← evaluate t b
  let (s,r) := u.allocate methodObject
  let (ic,x) ← evaluate r c
  let (sd,y) ← evaluate x d
  some (methods k i s ia sb ic sd,y)

def prepare : Program → Option (Frame × World)
  | .top p var ds => do
    let w ← beginScript p
    let (dec,t) ← evaluate w ds
    let (k,u) := newClass t false
    some (classFrame k var dec,u)
  | .elements p a b c d => do
    let w ← beginScript p
    let (k,t) := newClass w false
    prepareElements t k a b c d
  | .inner ns expr ds => do
    let (k,t) := newClass empty false
    let u ← preparePrivate k t ns
    let (dec,v) ← evaluate u ds
    let (l,z) := newClass v true
    some (localFrame k l expr dec,z)
  | .accessors expr ns => do
    let (k,t) := newClass empty false
    let (actions,u) := captureAuto k t ns
    let v ← defineAuto u actions
    some (autoFrame k expr actions,v)

inductive Prepared : Program → Frame → World → Prop where
  | top :
      beginScript p = some w → Evaluated w ds dec t → newClass t false = (k,u) →
      Prepared (.top p expr ds) (classFrame k expr dec) u
  | elements :
      beginScript p = some v → newClass v false = (k,w) →
      Evaluated w a ia m → m.allocate methodObject = (i,t) →
      Evaluated t b sb n → n.allocate methodObject = (s,r) →
      Evaluated r c ic x → Evaluated x d sd y →
      Prepared (.elements p a b c d) (methods k i s ia sb ic sd) y
  | inner :
      newClass empty false = (k,t) → preparePrivate k t ns = some u →
      Evaluated u ds dec v → newClass v true = (l,z) →
      Prepared (.inner ns expr ds) (localFrame k l expr dec) z
  | accessors :
      newClass empty false = (k,t) → captureAuto k t ns = (actions,u) →
      defineAuto u actions = some v →
      Prepared (.accessors expr ns) (autoFrame k expr actions) v

theorem bind_some {a : Option A} {f : A → Option B} {v : B} :
    a.bind f = some v ↔ ∃ x, a = some x ∧ f x = some v := by
  cases a with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | some x =>
    constructor
    · intro h; exact ⟨x,rfl,h⟩
    · rintro ⟨_,h,k⟩; cases h; exact k

theorem Prepared.run (ok : Prepared p f t) : prepare p = some (f,t) := by
  cases ok with
  | top h ev made =>
    rw [prepare]
    refine bind_some.mpr ⟨_,h,bind_some.mpr ⟨_,ev.run,?_⟩⟩
    dsimp only
    rw [made]
  | elements h made a i b s c d =>
    rw [prepare]
    refine bind_some.mpr ⟨_,h,?_⟩
    rw [made]
    dsimp only
    rw [prepareElements]
    refine bind_some.mpr ⟨_,a.run,?_⟩
    dsimp only
    rw [i]
    refine bind_some.mpr ⟨_,b.run,?_⟩
    dsimp only
    rw [s]
    exact bind_some.mpr ⟨_,c.run,bind_some.mpr ⟨_,d.run,rfl⟩⟩
  | inner outer priv ev made =>
    rw [prepare,outer]
    refine bind_some.mpr ⟨_,priv,bind_some.mpr ⟨_,ev.run,?_⟩⟩
    dsimp only
    rw [made]
  | accessors outer cap wrote =>
    rw [prepare,outer]
    dsimp only
    rw [cap]
    exact bind_some.mpr ⟨_,wrote,rfl⟩

end JsProof.Test262.DecoratorGroups
