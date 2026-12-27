import Test262ClassDefaultDerived

/-!
The nested constructor relation requires each parent edge, argument
projection and forwarded newTarget separately. A direct 'new bound'
substitutes its target and prepends the bound arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

section
variable {child original target self : ObjectId} {call : Build} {mode : Forward}
  {h t w : World} {args vs : List V}

theorem explicit_normal {b : Frame} :
    SuperCall.Evaluates (explicit child original call mode args) target {heap := h} (.normal self,b)
      ↔ ∃ u, Delivered child original call mode h args target self u ∧ b = ⟨u,some self⟩ := by
  constructor
  · intro ok
    cases ok with
    | normal found supplied gate called bound done =>
      dsimp only [explicit] at found supplied gate called bound done
      cases done
      obtain ⟨_,rfl⟩ := Prod.mk.inj found
      cases of_decide_eq_true gate
      cases projected : mode.project args with
      | none => rw [projected] at supplied;cases supplied
      | some values =>
        rw [projected] at supplied
        cases supplied
        rename_i values middle lookup
        dsimp only [construct] at called
        cases ran : call h values target with
        | none => rw [ran] at called;cases called
        | some pair =>
          obtain ⟨id,u⟩ := pair
          rw [ran] at called
          cases called
          cases bound
          exact ⟨u,⟨same_heap (Prod.mk.inj found).1,values,projected,ran⟩,rfl⟩
  · rintro ⟨u,⟨lookup,values,projected,ran⟩,rfl⟩
    refine .normal (fn := original) (t := ⟨h,none⟩) (args := values) (u := ⟨h,none⟩)
      (w := ⟨u,none⟩) (b := ⟨u,some self⟩) ?_ ?_ (decide_eq_true (Eq.refl original)) ?_ rfl rfl
    · dsimp only [explicit]
      rw [lookup]
    · dsimp only [explicit]
      rw [projected]
    · dsimp only [explicit]
      rw [(constructed_iff (original := original)).mpr ran]

theorem explicit_iff :
    explicitBuild child original call mode h args target = some (self,w) ↔
      Delivered child original call mode h args target self w := by
  constructor
  · intro ok
    unfold explicitBuild at ok
    cases ran : SuperCall.run (explicit child original call mode args) target {heap := h} with
    | mk tag t =>
      rw [ran] at ok
      cases tag with
      | normal id =>
        obtain ⟨u,done,rfl⟩ := explicit_normal.mp (SuperCall.run_iff.mp ran)
        dsimp only at ok
        rw [decide_eq_true (Eq.refl id)] at ok
        cases ok
        exact done
      | _ => cases ok
  · intro ok
    have ran := SuperCall.run_iff.mpr (explicit_normal.mpr ⟨w,ok,rfl⟩)
    rw [explicitBuild,ran]
    dsimp only
    rw [decide_eq_true (Eq.refl self)];rfl

theorem delivered_iff :
    derived child original call mode h args target = some (self,w) ↔
      Delivered child original call mode h args target self w := by
  cases mode with
  | default => exact default_iff
  | _ => exact explicit_iff

end

inductive Class where
  | base (layout : Layout) (body : Body)
  | derived (layout : Layout) (parent : Class) (mode : Forward)
  | bound (id : ObjectId) (parent : Class) (prepend : List V)

def Class.id : Class → ObjectId
  | .base layout _ | .derived layout .. => layout.ctor
  | .bound id .. => id

def Class.layout : Class → Option Layout
  | .base layout _ | .derived layout .. => some layout
  | .bound .. => none

def bindTarget (bound parent target : ObjectId) :=
  if target = bound then parent else target

def Class.build : Class → Build
  | .base _ body => ClassDefault.base body
  | .derived layout parent mode =>
    ClassDefault.derived layout.ctor parent.id parent.build mode
  | .bound id parent prepend => fun h args target =>
    parent.build h (prepend ++ args) (bindTarget id parent.id target)

inductive Creates (h : World) : Class → List V → ObjectId → ObjectId → World → Prop where
  | base (layout : Layout) :
    Built body h args target self w → Creates h (.base layout body) args target self w
  | derived {layout : Layout} {superclass : Class} :
    parent layout.ctor h = (.ok superclass.id,h) → mode.project args = some vs →
    Creates h superclass vs target self w →
    Creates h (.derived layout superclass mode) args target self w
  | bind {superclass : Class} {id : ObjectId} :
    Creates h superclass (prepend ++ args) (bindTarget id superclass.id target) self w →
    Creates h (.bound id superclass prepend) args target self w

variable {target self : ObjectId} {h w : World} {args : List V}

theorem creates_iff {cls : Class} : cls.build h args target = some (self,w) ↔
    Creates h cls args target self w := by
  induction cls generalizing args target with
  | base layout body =>
    constructor
    · intro ok;exact .base layout (built_iff.mp ok)
    · intro ok;cases ok with | base _ ran => exact built_iff.mpr ran
  | derived layout superclass mode ih =>
    rw [Class.build,delivered_iff]
    constructor
    · rintro ⟨found,vs,projected,ran⟩
      exact .derived found projected (ih.mp ran)
    · intro ok
      cases ok with
      | derived found projected built => exact ⟨found,_,projected,ih.mpr built⟩
  | bound id superclass prepend ih =>
    constructor
    · intro ok;exact .bind (ih.mp ok)
    · intro ok;cases ok with | bind ran => exact ih.mpr ran

theorem default_forwards {layout : Layout} {superclass : Class}
    (ok : Creates h (.derived layout superclass .default) args target self w) :
    Creates h superclass args target self w := by
  cases ok with
  | derived _ projected built => cases projected;exact built

theorem direct_bound {id : ObjectId} {superclass : Class} {prepend : List V}
    (ok : Creates h (.bound id superclass prepend) args id self w) :
    Creates h superclass (prepend ++ args) superclass.id self w := by
  cases ok with
  | bind ran =>
    rw [bindTarget,ite_eq_left rfl] at ran
    exact ran
end JsProof.Test262.ClassDefault
