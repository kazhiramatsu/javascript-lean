import Test262TemporalDayEdgeCall
import ObjectGlobalBindingRules

/-!
In Script mode a var is a writable global data property. Parameterize its frame rule by all other keys. Consecutive zdt assignments overwrite the same property. A const instead uses a lexical binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)
open TemporalRoundGuard (config)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Seen)
open RoundGuard (Settings Inspected decideBag)
variable {S : Type} {w u v t z : World S} {i j fn : ObjectId} {r : Realm}
  {p : Local} {x : Receiver} {b : Bag} {opts : Option Bag} {a : Action} {q : Row}
open IntrinsicOwn (HasSlot)
open TemporalBuiltin (ValueSlot)
open ISO.Bounds (zoneNS)
open TemporalRoundGuard (Trace trace Argument)
open TemporalInvalid (caught)
variable {e : Env} {strict : Bool}

open Objects.TopLevel (globalWrite varProperty)
abbrev Globals := TopLevel.Env

def Declared (strict : Bool) (name : String) (v : V) : Prop :=
  ∀ global : Object, global.own (key name) = none → global.extensible = true →
    ∃ a b : Globals,
      (TopLevel.Env.mk global []).declare (.script strict) (key name) .variable = some a ∧
      a.read (.script strict) (key name) = some .undef ∧
      a.assign (.script strict) (key name) v = some b ∧
      b.read (.script strict) (key name) = some v ∧
      b.target.own (key name) = some (varProperty v) ∧
      ∀ k, k ≠ key name → b.target.own k = global.own k

theorem declared (s : Bool) (name : String) (v : V) : Declared s name v := by
  intro g absent ext
  obtain ⟨a,b,h,r,_,w,t,k,_,f⟩ :=
    TopLevel.script_shadow (env := ⟨g,[]⟩) (key := key name) rfl absent ext s v
  exact ⟨a,b,h,r,w,t,k,f⟩

def zdt := key "zdt"

def update (g : Object) (v : V) := globalWrite ⟨g,[]⟩ zdt v

def Written (s : Bool) (g : Object) (prev : V) (i : ObjectId) :=
  let old := update g prev
  let current := update old.target (.object i)
  old.assign (.script s) zdt (.object i) = some current ∧
    current.read (.script s) zdt = some (.object i) ∧
    ∀ k, k ≠ zdt → current.target.own k = old.target.own k

theorem written (s : Bool) (g : Object) (prev : V) (i : ObjectId) : Written s g prev i :=
  ⟨TopLevel.assign_script (env := ⟨g,[]⟩) (key := zdt) rfl s prev (.object i),
    TopLevel.read_script (env := ⟨(update g prev).target,[]⟩) (key := zdt) rfl s _,
    fun _ diff => Object.own_put_other _ diff _⟩

def DeclaredOptions (strict : Bool) (opts : Option Bag) (j : ObjectId) :=
  ∀ b, opts = some b → Declared strict "roundTo" (.object j)

def Saved (strict : Bool) (x : Receiver) (i : ObjectId) :=
  let value : V := .primitive (.big x.epoch)
  Declared strict "nsMaxInstant" value ∧ Declared strict "epochNs" value ∧
    Declared strict "zdt" (.object i)

theorem saved (strict : Bool) (x : Receiver) (i : ObjectId) : Saved strict x i :=
  ⟨declared _ _ _,declared _ _ _,declared _ _ _⟩

end JsProof.Test262.TemporalDayEdge
