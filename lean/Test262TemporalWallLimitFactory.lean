import Test262TemporalWallLimitBranch

/-!
Each loop iteration receives the current index value from a newly created array. It installs a separate options bag and reads all three fields. After exhaustion the call with an ignored offset takes the compatible policy.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}
variable {s : Site} {p : Program} {policy : Policy} {ignore : Bool}
open TemporalBuiltin (Resolved)
open TemporalInvalid (New Ready Invoked)

open TemporalPrecision (Bag Seen Pristine visible)
open Options (Field)
open TemporalTypes (Walk)
def factorySite : Site := ⟨.zonedDateTime,.fromString⟩

def mode (p : Policy) : V := .primitive (.text (name p))
def modeOf (v : V) := modes.find? fun p => decide (mode p = v)

theorem roundTrip (p : Policy) : modeOf (mode p) = some p := by cases p <;> decide

def bag (ignore : Bool) (p : Policy) : Bag :=
  if ignore then .literal [(.offset,GeneratorMeta.str "ignore")]
  else .literal [(.disambiguation,mode p)]

structure Settings (w : World S) (i : ObjectId) (ignore : Bool) (p : Policy) : Prop where
  first : Seen w i (bag ignore p) .disambiguation
  next : Seen w i (bag ignore p) .offset
  last : Seen w i (bag ignore p) .overflow
  policy : (bag ignore p).lookup .disambiguation = (if ignore then .undef else mode p)
  offset : (bag ignore p).lookup .offset = (if ignore then GeneratorMeta.str "ignore" else .undef)
  fallback : (bag ignore p).lookup .overflow = .undef
  valid : Options.read false (name p) .disambiguation = .next

theorem settings (clean : Pristine r fn w)
    (node : w.heap.node i = some ((bag ignore policy).object r fn)) :
    Settings w i ignore policy := by
  have reads := visible clean node
  exact ⟨reads _,reads _,reads _,by cases ignore <;> rfl,by cases ignore <;> rfl,
    by cases ignore <;> rfl, by cases policy <;> rfl⟩

def From (strict : Bool) (r : Realm) (fn : ObjectId) (x : Text) (ignore : Bool)
    (p : Policy) (w z : World S) :=
  Resolved strict w.heap r.root r.fn factorySite.target ∧
    ∃ t, t = w.push ((bag ignore p).object r fn) none ∧
      Settings t w.heap.nodes.length ignore p ∧ Refusal r t x ignore p z

theorem fromCall (strict : Bool) (live : Live r factorySite w) (clean : Pristine r fn w)
    (ok : WallLimit.check ignore x = true) (p : Policy) :
    ∃ z, From strict r fn x ignore p w z ∧ w.extendsHeap z := by
  obtain ⟨_,node,_,wt⟩ := World.push_state w ((bag ignore p).object r fn) none
  obtain ⟨z,err⟩ := refuse (live.preserved wt) ok p
  exact ⟨_,⟨live.resolved strict,_,rfl,settings (clean.more wt) node,err⟩,
    World.append wt err.preserve⟩

def iteration (strict : Bool) (r : Realm) (fn : ObjectId) (x : Text) (y : V) (w z : World S) :=
  ∃ p, modeOf y = some p ∧ From strict r fn x false p w z

def Factory (strict : Bool) (r : Realm) (fn : ObjectId) (w : World S) (x y : Text) (z : World S) :=
  ∃ a t u, TemporalTypes.Literal r w (modes.map mode) a t ∧
    Walk (iteration strict r fn x) a 4 t 0 (modes.map mode) u ∧
    From strict r fn y true .compatible u z

theorem factoryRun {y} (strict : Bool) (live : Live r factorySite w) (clean : Pristine r fn w)
    (ok : WallLimit.check false x = true) (later : WallLimit.check true y = true) :
    ∃ z, Factory strict r fn w x y z := by
  obtain ⟨a,t,array,ready,wt⟩ := TemporalTypes.literal r w
    (vs := modes.map mode) (by decide)
  have step : ∀ v (u : World S), t.extendsHeap u → (modeOf v).isSome = true →
      ∃ z, iteration strict r fn x v u z ∧ u.extendsHeap z := by
    intro v u tu present
    cases h : modeOf v with
    | none => rw [h] at present; cases present
    | some p =>
      have wu := World.append wt tu
      obtain ⟨z,run,uz⟩ := fromCall strict (live.preserved wu) (clean.more wu) ok p
      exact ⟨_,⟨_,h,run⟩,uz⟩
  obtain ⟨u,loop,tu⟩ := TemporalTypes.walk (iteration strict r fn x)
    (fun y => (modeOf y).isSome) ready step (by decide)
  have wu := World.append wt tu
  obtain ⟨z,last,_⟩ := fromCall strict (live.preserved wu) (clean.more wu) later .compatible
  exact ⟨_,_,_,_,array,loop,last⟩

end JsProof.Test262.TemporalWallLimit
