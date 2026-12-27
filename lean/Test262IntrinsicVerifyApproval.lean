import Test262IntrinsicVerifySites

/-!
The descriptor-value expression is either missing, an exact reread of the
target reference, or a literal matching function metadata. Only non-callable
objects qualify for the paired TypeError assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Expected.matches (s : Site) : Expected → Bool
  | .absent => true
  | .self => match s.slot with | .direct => true | _ => false
  | .literal v => match s.slot with
    | .direct => false
    | _ => decide (v = s.slot.raw .undef)

def Extra.matches (s : Site) : Extra → Bool
  | .none => true
  | .repeatType expected => decide (s.tag.answer = expected)
  | .readName expected =>
    match s.slot with
    | .name _ => decide (s.slot.raw .undef = expected)
    | _ => false
  | .attempts => match s.tag with | .object => true | _ => false

def Program.agrees (p : Program) (s : Site) : Bool :=
  s.slot.safe &&
  decide (s.tag.answer = p.expected) &&
  p.extra.matches s &&
  decide (p.fields.writable = s.writable) &&
  !p.fields.enumerable &&
  decide (p.fields.configurable = s.configurable) &&
  p.fields.value.matches s

def Program.check (p : Program) : Bool :=
  match p.site with
  | some s => p.agrees s
  | none => false

structure Approved (p : Program) (s : Site) : Prop where
  found : p.site = some s
  safe : s.slot.safe = true
  answer : s.tag.answer = p.expected
  next : p.extra.matches s = true
  writes : p.fields.writable = s.writable
  hidden : p.fields.enumerable = false
  delete : p.fields.configurable = s.configurable
  old : p.fields.value.matches s = true

variable {p : Program} {s : Site}

theorem approved_iff : p.check = true ↔ ∃ s, Approved p s := by
  constructor
  · intro yes
    rw [Program.check] at yes
    cases found : p.site with
    | none => rw [found] at yes; cases yes
    | some site =>
      rw [found] at yes
      change p.agrees site = true at yes
      simp only [Program.agrees,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at yes
      obtain ⟨⟨⟨⟨⟨⟨safe,answer⟩,next⟩,writes⟩,hidden⟩,delete⟩,old⟩ := yes
      exact ⟨site,found,safe,answer,next,writes,hidden,delete,old⟩
  · rintro ⟨s,ok⟩
    rw [Program.check,ok.found]
    change p.agrees s = true
    rw [Program.agrees,ok.safe,decide_eq_true ok.answer,ok.next,decide_eq_true ok.writes,
      ok.hidden,decide_eq_true ok.delete,ok.old]
    rfl
end JsProof.Test262.IntrinsicVerify
