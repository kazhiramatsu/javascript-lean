import Test262ObjectAttributesLocked
import ObjectForInExact

/-!
An unqualified for-in reference is resolved only when a name is actually yielded. Every emitted name updates a real global binding before performing the postfix increment on the same global object. Ordinary reads consult the full current heap throughout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectAttributes
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open ReferenceDelete (context start put read own ordinary constant)
open ReferenceFields (World get write hooks CheckedGet CheckedSet)
open AnnexProperty (allowed permit)
open AccessorCatalogue (Family realm numeric)

open Objects.ForIn (Body Walk run still)
open Compound.ArithmeticNumber (sum)
open ReferenceUpdate (lexical op)

/-- The increment uses binary64 addition with short certificates
for the first three steps. -/
theorem three : sum (.ofNat 2) (.ofNat 1) = some (.ofNat 3) := by decide +kernel

def add (x y : Number) :=
  if x = .ofNat 2 ∧ y = .ofNat 1 then some (.ofNat 3)
  else ReferenceCounter.add x y

theorem adjusted (v : V) :
    Objects.Update.adjust add .inc v = Objects.Update.adjust sum .inc v := by
  cases v with
  | primitive p =>
    cases p with
    | number x =>
      have eq : add x (.ofNat 1) = sum x (.ofNat 1) := by
        rw [add]
        split
        · rename_i yes
          rw [yes.1]
          exact three.symm
        · exact ReferenceCounter.add_eq _ _
      rw [Objects.Update.adjust,Objects.Update.adjust]
      exact congrArg (fun q : Option Number => q.bind (fun n => some (numeric n))) eq
    | _ => rfl
  | _ => rfl

def actions (strict : Bool) := {lexical strict "count" with sum := add}

def update (strict : Bool) (name : String) : Body Unit := fun k h => do
  let t ← put name (constant (.primitive (.text k))) h strict
  let (.normal _,t) ← Objects.Update.run (actions strict) (op .after) t | none
  pure t

def Updated (strict : Bool) (name : String) (k : Text) (h t : World) :=
  ∃ u v old, Objects.Assignment.Executes
      (ReferenceDelete.actions strict name (constant (.primitive (.text k)))) h (.normal v,u) ∧
    Objects.Update.Executes (lexical strict "count") (op .after) u (.normal old,t)

theorem update_iff {strict name k h t} :
    update strict name k h = some t ↔ Updated strict name k h t := by
  constructor
  · intro ok
    obtain ⟨u,wrote,ok⟩ := unpack ok
    obtain ⟨v,assigned⟩ := ReferenceDelete.inserted.mp wrote
    obtain ⟨⟨exit,_⟩,ran,ok⟩ := unpack ok
    cases exit <;> cases ok
    obtain ⟨i,a,r,y,b,old,s,next,lhs,right,cast,adjust,write,eq⟩ :=
      Objects.Update.normal_iff.mp (Objects.Update.run_iff.mp ran)
    refine ⟨u,v,_,assigned,Objects.Update.normal_iff.mpr
      ⟨i,a,r,y,b,old,s,next,lhs,right,cast,?_,write,eq⟩⟩
    exact (adjusted old).symm.trans adjust
  · rintro ⟨u,v,val,assigned,updateProof⟩
    obtain ⟨i,a,r,y,b,old,s,next,lhs,right,cast,adjust,write,eq⟩ :=
      Objects.Update.normal_iff.mp updateProof
    have exec : Objects.Update.Executes (actions strict) (op .after) u (.normal val,t) := by
      refine Objects.Update.normal_iff.mpr ⟨i,a,r,y,b,old,s,next,lhs,right,cast,?_,write,eq⟩
      exact (adjusted old).trans adjust
    exact repack (ReferenceDelete.inserted.mpr ⟨v,assigned⟩) (repack (Objects.Update.run_iff.mpr exec) rfl)

def iterate (strict : Bool) (name : String) (h : World) (id : ObjectId) :=
  run (update strict name) 64 h (Objects.ForIn.start id)

theorem actual {strict name h id keys t}
    (ok : iterate strict name h id = some (keys,t)) :
    Walk (update strict name) h (Objects.ForIn.start id) keys t ∧ keys.Nodup :=
  ⟨Objects.ForIn.sound ok,(Objects.ForIn.sound ok).once⟩

/-- A no-yield traversal never resolves the left-hand target and never
executes the loop body, regardless of its abrupt behavior. -/
theorem unentered {S : Type} {h t : Objects.Heap S} {c}
    (empty : Walk still h c [] t) (action : Body S) : Walk action h c [] t := by
  generalize eq : ([] : List Text) = ks at empty
  induction empty with
  | done step => exact .done step
  | skip step _ ih => exact .skip step (ih eq)
  | emit => cases eq

def initialized : World :=
  realm.setNode 0 (AccessorCatalogue.global.put (key "count") (ReferenceDelete.cell (num 0)))

theorem hiddenWalk : Walk still initialized (Objects.ForIn.start number) [] initialized :=
  Objects.ForIn.run_iff.mp ⟨64,rfl⟩

theorem untouched (body : Body Unit) {keys t}
    (walk : Walk body initialized (Objects.ForIn.start number) keys t) :
    keys = [] ∧ t = initialized :=
  walk.deterministic (unentered hiddenWalk body)

theorem invisible (k : Text) : ¬Objects.ForIn.Visible initialized (some number) k := by
  intro yes
  have bad := ((hiddenWalk.exact number).2.2 k).mpr yes
  cases bad

def hiddenCount (strict : Bool) (limit : Nat) : Option World := do
  let h ← put "count" (constant (num 0)) (prepare ["count"]) strict
  let (.object id,h) ← read "Number" strict h | none
  let (_,h) ← iterate strict "p" h id
  let (.primitive (.number n),h) ← read "count" strict h | none
  guard (!n.gt (.ofNat limit))
  pure h

theorem hidden_safe (strict : Bool) :
    hiddenCount strict 0 = some initialized ∧ own initialized "p" = none ∧
    own initialized "count" = some (ReferenceDelete.cell (num 0)) := by
  cases strict <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ObjectAttributes
