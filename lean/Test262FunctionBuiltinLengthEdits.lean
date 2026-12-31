import ObjectEffects
import Test262FunctionBuiltinLengthRealm

/-! One loop body. A failed sloppy [[Set]] consumes no exception. The following definition converts a fresh descriptor and installs a new own data property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open FunctionSurface (read erase has own write define putValue call)
open Test262.Properties (same same_iff)

inductive Expected where
  | natural (n : Nat)
  | hypot
  deriving Lean.ToExpr

structure Assertions where
  deleted : Bool
  direct : Bool
  present : Bool
  beforeWrite : Expected
  afterWrite : Expected
  afterDefine : Expected
  deriving Lean.ToExpr

def follows (h : Store) (owner : String) (o : ObjectId) (k : String) (i : ObjectId) :=
  (read h host (key owner) == some (.object o)) &&
    (read h o (key k) == some (.object i))

def hypot (h : Store) := follows h "Math" 2 "hypot" 8

def observes (h : Store) (i : ObjectId) (expected : Expected) : Bool := Id.run do
  let some v := read h i lengthKey | return false
  match expected with
  | .natural n => return same v (num n)
  | .hypot => return hypot h && same v (.object 8)

def stored (t : Store) (i : ObjectId) :=
  (t.node i).bind fun obj => obj.own lengthKey

def runBody (a : Assertions) (h : Store) (i : ObjectId) : Option Store := do
  let (true,bound) ← write h host binding (.object i) | none
  let (d,u) ← erase bound i lengthKey
  let o ← own u i lengthKey
  let p ← has u i lengthKey
  guard (same (flag d) (flag a.deleted) &&
    (read u i (key "hasOwnProperty") == some (.object 7)) &&
    same (flag o) (flag a.direct) && same (flag p) (flag a.present) &&
    observes u i a.beforeWrite && hypot u)
  let (false,m) ← write u i lengthKey (.object 8) | none
  guard (observes m i a.afterWrite && follows m "Object" 11 "defineProperty" 9 && hypot m)
  let t ← define 0 m i lengthKey (.object 8)
  guard (observes t i a.afterDefine && decide (stored t i = some (.data (.object 8) false false false)))
  return t

def Reads (h : Store) (i : ObjectId) (k : Key) (j : ObjectId) :=
  Get call h i k (.object i) 4 (.normal (.object j),h)

theorem follows_path {h s o k i} (ok : follows h s o k i = true) :
    Reads h host (key s) o ∧ Reads h o (key k) i := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨FunctionSurface.read_get (eq_of_beq left),FunctionSurface.read_get (eq_of_beq right)⟩

def Observed (h : Store) (i : ObjectId) (e : Expected) : Prop :=
  match e with
  | .natural n => Get call h i lengthKey (.object i) 4 (.normal (num n),h)
  | .hypot => Reads h host (key "Math") 2 ∧ Reads h 2 (key "hypot") 8 ∧ Reads h i lengthKey 8

theorem observed {h i e} (ok : observes h i e = true) : Observed h i e := by
  unfold observes at ok
  cases r : read h i lengthKey with
  | none => rw [r] at ok; cases ok
  | some v =>
    rw [r] at ok
    cases e with
    | natural n =>
      have eq : v = num n := (same_iff _ _).mp ok
      exact FunctionSurface.read_get (r.trans (congrArg some eq))
    | hypot =>
      have both : (hypot h && same v (.object 8)) = true := ok
      obtain ⟨m,t⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨a,b⟩ := follows_path m
      exact ⟨a,b,FunctionSurface.read_get (r.trans (congrArg some ((same_iff _ _).mp t)))⟩

def Body (a : Assertions) (h : Store) (i : ObjectId) (t : Store) : Prop :=
  ∃ b u m obj hit,
    Set call h host binding (.object i) (.object host) 4 (.normal true,b) ∧
    Deletion.Removed b i lengthKey (.normal a.deleted,u) ∧
    Reads u i (key "hasOwnProperty") 7 ∧
    u.node i = some obj ∧ (obj.own lengthKey).isSome = a.direct ∧
    Search u i lengthKey 4 hit ∧ hit.isSome = a.present ∧
    Observed u i a.beforeWrite ∧
    Reads u host (key "Math") 2 ∧ Reads u 2 (key "hypot") 8 ∧
    Set call u i lengthKey (.object 8) (.object i) 4 (.normal false,m) ∧
    m = u ∧ putValue false (.object 8) false = .normal (.object 8) ∧
    Observed m i a.afterWrite ∧
    Reads m host (key "Object") 11 ∧ Reads m 11 (key "defineProperty") 9 ∧
    Reads m host (key "Math") 2 ∧ Reads m 2 (key "hypot") 8 ∧
    FunctionSurface.define 0 m i lengthKey (.object 8) = some t ∧ Observed t i a.afterDefine ∧
    stored t i = some (.data (.object 8) false false false)

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases ok

theorem boolean {x y} (h : same (flag x) (flag y) = true) : x = y :=
  Datum.flag.inj (Objects.Value.primitive.inj ((same_iff _ _).mp h))

theorem body {a h i t} (ok : runBody a h i = some t) : Body a h i t := by
  obtain ⟨⟨bit,b⟩,setHost,r⟩ := Assign.bind_some_iff.mp ok
  cases bit with
  | false => cases r
  | true =>
    obtain ⟨⟨d,u⟩,del,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨o,ownAt,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨p,hasAt,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨_,first,r⟩ := Assign.bind_some_iff.mp r
    have z := guarded first
    simp only [Bool.and_eq_true_iff] at z
    obtain ⟨⟨⟨⟨⟨delOk,hasOwn⟩,ownOk⟩,present⟩,before⟩,rhs⟩ := z
    obtain ⟨obj,node,field⟩ := FunctionSurface.own_at ownAt
    obtain ⟨hit,find,existsAt⟩ := FunctionSurface.has_search hasAt
    obtain ⟨x,y⟩ := follows_path rhs
    obtain ⟨⟨bit,m⟩,put,r⟩ := Assign.bind_some_iff.mp r
    cases bit with
    | true => cases r
    | false =>
      obtain ⟨_,second,r⟩ := Assign.bind_some_iff.mp r
      obtain ⟨t',edit,r⟩ := Assign.bind_some_iff.mp r
      obtain ⟨_,third,r⟩ := Assign.bind_some_iff.mp r
      cases r
      have z := guarded second
      simp only [Bool.and_eq_true_iff] at z
      obtain ⟨⟨mid,defn⟩,rhs'⟩ := z
      obtain ⟨k,l⟩ := follows_path defn
      obtain ⟨x',y'⟩ := follows_path rhs'
      obtain ⟨last,descriptor⟩ := Bool.and_eq_true_iff.mp (guarded third)
      rw [boolean delOk] at del
      exact ⟨b,u,m,obj,hit,FunctionSurface.written setHost,FunctionSurface.erased del,
        FunctionSurface.read_get (eq_of_beq hasOwn),node,field.trans (boolean ownOk),find,
        existsAt.trans (boolean present),observed before,x,y,FunctionSurface.written put,
        (FunctionSurface.written put).reject_preserves,rfl,
        observed mid,k,l,x',y',edit,observed last,of_decide_eq_true descriptor⟩

end JsProof.Test262.FunctionBuiltinLength
