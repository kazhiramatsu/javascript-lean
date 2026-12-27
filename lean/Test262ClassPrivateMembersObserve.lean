import Test262ClassPrivateMembersRead

/-!
The own-property test consults the receiver, while in and ordinary
reads walk prototypes. Legacy lookups use descriptor selection and
do not call accessors. Inserting any private element is invisible
to all four observations, for every key and slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

def plain : Option Found → Option V
  | none => some .undef
  | some ⟨_,.data v ..⟩ => some v
  | _ => none

def decode (o : Object) (k : Key) (hit : Option Found) : Observer → Option V
  | .own => some (.primitive (.flag (o.own k).isSome))
  | .has => some (.primitive (.flag hit.isSome))
  | .legacy side => some (Legacy.answer side hit)
  | .read => plain hit

def observe (h : World) (i : ObjectId) (k : Key) (op : Observer) : Option V := do
  let o ← h.node i
  let hit ← search h i k h.nodes.length
  decode o k hit op

def Observed (h : World) (i : ObjectId) (k : Key) (op : Observer) (v : V) :=
  ∃ o hit, h.node i = some o ∧ Search h i k h.nodes.length hit ∧ decode o k hit op = some v

def check (h : World) (i : ObjectId) (a : Assertion) : Bool :=
  decide (observe h i name a.op = some (.primitive a.expected))

inductive Verified (h : World) (i : ObjectId) : List Assertion → Prop where
  | done : Verified h i []
  | next {a as} : Observed h i name a.op (.primitive a.expected) → Verified h i as →
      Verified h i (a::as)

variable {h : World} {i : ObjectId} {k : Key} {op : Observer} {v : V}
  {side : Side} {as : List Assertion}

theorem observe_iff : observe h i k op = some v ↔ Observed h i k op v := by
  constructor
  · intro ok
    obtain ⟨o,node,more⟩ := unpack ok
    obtain ⟨hit,found,done⟩ := unpack more
    exact ⟨o,hit,node,search_iff.mpr found,done⟩
  · rintro ⟨o,hit,node,found,done⟩
    exact repack node (repack found.run done)

theorem Observed.get (seen : Observed h i k .read v) (call : Calls Memory) :
    Get call h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨_,hit,_,found,done⟩ := seen
  apply get_iff.mpr
  rw [Objects.get,found.run]
  cases hit with
  | none => cases done;rfl
  | some hit =>
    obtain ⟨_,d⟩ := hit
    cases d <;> cases done
    rfl

theorem Observed.accessor (seen : Observed h i k (.legacy side) v)
    (r : Boxing.Realm Memory) (callable : World → ObjectId → Bool)
    (convert : World → V → Option (Outcome Memory Key)) :
    Legacy.Lookup (Legacy.ordinary r callable convert) side k h i h.nodes.length (.normal v,h) := by
  obtain ⟨_,hit,_,found,done⟩ := seen
  cases done
  exact Legacy.ordinary_lookup found

def textKey (h : World) : V → Option (Outcome Memory Key)
  | .primitive (.text chars) => some (.normal (.string chars),h)
  | _ => none

theorem Observed.lookup {chars : Text}
    (seen : Observed h i (.string chars) (.legacy side) v)
    (r : Boxing.Realm Memory) (callable : World → ObjectId → Bool) :
    Legacy.Executes (Legacy.ordinary r callable textKey) h (.lookup side)
      (.object i) (.primitive (.text chars)) .undef (.normal v,h) := by
  exact .operation (i := i) (t := h) (u := h) (action := .lookup side)
    (k := .string chars) rfl rfl rfl (seen.accessor r callable textKey)

theorem verified_iff : as.all (check h i) = true ↔ Verified h i as := by
  induction as with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true,check,decide_eq_true_eq,observe_iff,ih]
    constructor
    · rintro ⟨yes,rest⟩;exact .next yes rest
    · intro ok;cases ok with | next yes rest => exact ⟨yes,rest⟩

theorem invisible (h : World) (a : Address) (s : Slot) (i : ObjectId) (k : Key) (op : Observer) :
    observe (Classes.putSlot h a s) i k op = observe h i k op := by
  unfold observe
  rw [Classes.not_property]
  rfl

theorem Verified.install (ok : Verified h i as) (a : Address) (s : Slot) :
    Verified (Classes.putSlot h a s) i as := by
  induction ok with
  | done => exact .done
  | next seen _ ih =>
    refine .next (observe_iff.mp ?_) ih
    rw [invisible]
    exact observe_iff.mpr seen
end JsProof.Test262.ClassPrivateMembers
