import ObjectRegExpForwardReference

/-! RegExpCreate resolves a backreference against the complete
capture table. The named case requires exactly one matching slot
in this fragment. Missing or ambiguous names cannot be interpreted
as non-participating captures. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLink
open Values (Text)
open RegExpNames (Names)
open RegExpContext (Term)
open RegExpReferenceNames (Single)

inductive Piece where
  | term (q : Term)
  | number (n : Nat)
  | named (name : Text)

def resolve (ns : Names) : Piece → Option Term
  | .term p => some p
  | .number n => if 1 ≤ n ∧ n ≤ ns.length then some (.back n) else none
  | .named key => RegExpReferenceNames.read key ns

inductive Resolved (ns : Names) : Piece → Term → Prop
  | term : Resolved ns (.term p) p
  | number : 1 ≤ n → n ≤ ns.length → Resolved ns (.number n) (.back n)
  | named : Single key ns n → Resolved ns (.named key) (.back n)

theorem resolve_iff : resolve ns x = some p ↔ Resolved ns x p := by
  constructor
  · intro ok
    cases x with
    | term => cases ok;exact .term
    | number =>
      rw [resolve] at ok
      split at ok
      next lim => cases ok;exact .number lim.1 lim.2
      next => cases ok
    | named =>
      obtain ⟨_,one,rfl⟩ := RegExpReferenceNames.read_iff.mp ok
      exact .named one
  · intro ok
    cases ok with
    | term => rfl
    | number lo hi => rw [resolve,ite_eq_left (And.intro lo hi)]
    | named single => exact RegExpReferenceNames.read_iff.mpr ⟨_,single,rfl⟩

theorem valid_name (ok : resolve ns (.named key) = some q) :
    ∃ i, q = .back i ∧ 1 ≤ i ∧ i ≤ ns.length ∧
      ∀ j, RegExpReferenceNames.NamesAt key 1 ns j → j = i := by
  cases resolve_iff.mp ok with
  | named single => exact ⟨_,rfl,single.only.2⟩

def link (ns : Names) : List Piece → Option Term
  | [] => some (.basic .empty)
  | a :: xs => do return .seq (← resolve ns a) (← link ns xs)

inductive Linked (ns : Names) : List Piece → Term → Prop
  | done : Linked ns [] (.basic .empty)
  | more : Resolved ns a p → Linked ns xs q → Linked ns (a :: xs) (.seq p q)

theorem link_iff : link ns xs = some q ↔ Linked ns xs q := by
  constructor
  · intro ok
    induction xs generalizing q with
    | nil => cases ok;exact .done
    | cons a xs ih =>
      obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,next,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .more (resolve_iff.mp hit) (ih next)
  · intro ok
    induction ok with
    | done => rfl
    | more one _ ih => rw [link,resolve_iff.mpr one,ih];rfl

theorem forward (valid : Single name ns i) (rest : link ns xs = some p)
    (u : Bool) (s : Text) :
    link ns (.named name :: xs) = some (.seq (.back i) p) ∧
      (RegExpNamedContext.Program.mk (.seq (.back i) p) ns u).find s =
        (RegExpNamedContext.Program.mk p ns u).find s :=
  ⟨link_iff.mpr (.more (.named valid) (link_iff.mp rest)),unchanged i ⟨p,ns,u⟩ s⟩

end JsProof.Objects.RegExpLink
