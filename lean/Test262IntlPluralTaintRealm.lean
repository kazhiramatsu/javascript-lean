import Test262IntlPluralMembersRealm
import ObjectIntlPrototypeTaintAccess
import ObjectIntlPluralPrior
import Test262IntlPluralExactCheck

/-!
Stateful type-setter counterexample. Each projected Object.prototype accessor can throw on an ordinary inherited write. PluralRules constructs with null-prototype options, initializes slots and resolves a category for a primitive number without such a write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralTaint
open Values Objects


open GeneratorMeta (Store V key)
open Objects.Intl
open PrototypeTaint (slots place Completed completed blank setter thrower)
open IntlConstruction (Proper proper selected calls proto)

def keys := slots ["type"]
def poisoned := place {} 21 keys
def initial : Store :=
  let h := IntlPluralMembers.frame.setNode 0 poisoned
  {h with nodes := h.nodes ++ List.replicate keys.length setter}

def made := (initial.allocate (ConstructorRealm.instanceObject proto)).2
def ready := EmptyOptions.fresh made
def brand := register (fun _ _ => false) 26 .plural

theorem applied : Completed {} 21 keys poisoned := completed blank _ _

theorem created : Proper .plural .omitted initial 26 made :=
  proper (selected (by kernel_rfl)) (by kernel_rfl)

def Fires (k : Key) (value : V) :=
  set thrower ready 26 k value (.object 26) 3 =
    some (.throwValue (.object ready.nodes.length),(ready.allocate {prototype:=some 2}).2)

theorem fires {k : Key} (hit : k ∈ keys) (value : V) : Fires k value := by
  obtain ⟨i,desc⟩ := applied.inherited k hit
  have empty : (ConstructorRealm.instanceObject proto).own k = none := rfl
  have absent : IntlPluralMembers.holder.own k = none := by
    change k ∈ [Options.field "type",Options.field "__type",Options.field "_type",
      Options.field "type_",Options.field "type__"] at hit
    repeat rw [List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|bad
    all_goals first | rfl | cases bad
  have path : Search ready 26 k 3 (some ⟨0,PrototypeTaint.trap i⟩) :=
    .parent (o:=ConstructorRealm.instanceObject proto) rfl empty rfl
      (.parent (o:=IntlPluralMembers.holder) rfl absent rfl (.own (o:=poisoned) rfl desc))
  rw [Fires,Objects.set,search_iff.mp path]
  rfl

theorem poison_kept : ready.node 0 = some poisoned := rfl

theorem read : Get calls ready 26 (key "select") (.object 26) 2
    (.normal (.object 11),ready) := get_iff.mpr rfl

def category (n : Nat) :=
  ∀ (ops : Strings.Ops Unit), ops.codec = IntlLocaleRange.codec → ∀ rules,
    PluralExact.single rules brand ops ready (.object 26) (PluralExact.num n) =
      some (.normal (rules.cardinal (.ofNat n)),ready)

def previous (n : Nat) :=
  ∀ (ops : Strings.Ops Unit) (A : Type) (next : PluralExact.Proceed Unit A),
    PluralExact.prior brand ops ready (.object 26) (PluralExact.num n) none next =
      next (.ofNat n) none ready

theorem current {n} (ok : IntlPluralExact.numeralOK n = true) : category n := by
  intro ops valid rules
  exact PluralExact.scalar (initialized_here _ _ _) ((IntlPluralExact.convert ok valid ready).2 false) rules

theorem prior (n) : previous n := by
  intro ops A k
  rw [PluralExact.prior,accepts (initialized_here _ _ _)]
  rfl

end JsProof.Test262.IntlPluralTaint
