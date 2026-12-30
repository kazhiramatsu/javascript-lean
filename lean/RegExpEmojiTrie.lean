import RegExpClassInputs

/-! UTS #51 property names denote sets of words in Unicode scalar values.
A terminal is labelled with its individual property and the edition bit.
A continuation may coexist with a terminal at the same trie position. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.RegExp.Emoji

inductive Edition where
  | v16 | v17
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Category where
  | basic | keycap | flag | tag | modifier | zwj | rgi
  deriving Lean.ToExpr, DecidableEq, Repr

def Category.label : Category → String
  | .basic => "Basic_Emoji"
  | .keycap => "Emoji_Keycap_Sequence"
  | .flag => "RGI_Emoji_Flag_Sequence"
  | .tag => "RGI_Emoji_Tag_Sequence"
  | .modifier => "RGI_Emoji_Modifier_Sequence"
  | .zwj => "RGI_Emoji_ZWJ_Sequence"
  | .rgi => "RGI_Emoji"

inductive Trie where
  | empty
  | hit (name : Category) (added : Bool) (rest : Trie)
  | split (lo hi : Nat) (child lower upper : Trie)

def lookup : Trie → List Nat → Option (Category × Bool)
  | .hit c fresh _,[] => some (c,fresh)
  | .hit _ _ rest,ws => lookup rest ws
  | .split lo hi child lower upper,w :: ws =>
    if w < lo then lookup lower (w :: ws) else
    if hi < w then lookup upper (w :: ws) else lookup child ws
  | _,_ => none
termination_by structural trie => trie

inductive Found : Trie → List Nat → Category → Bool → Prop where
  | here : Found (.hit k a rest) [] k a
  | pass : Found rest (w :: ws) k a → Found (.hit p b rest) (w :: ws) k a
  | lower : w < lo → Found lower (w :: ws) k a →
      Found (.split lo hi child lower upper) (w :: ws) k a
  | higher : lo ≤ w → hi < w → Found upper (w :: ws) k a →
      Found (.split lo hi child lower upper) (w :: ws) k a
  | inside : lo ≤ w → w ≤ hi → Found child ws k a →
      Found (.split lo hi child lower upper) (w :: ws) k a

theorem lookup_iff {t : Trie} {ns : List Nat} :
    lookup t ns = some (p,b) ↔ Found t ns p b := by
  constructor
  · induction t generalizing ns with
    | empty => cases ns <;> intro h <;> cases h
    | hit k a rest ih =>
      cases ns with
      | nil => intro h;cases h;exact .here
      | cons w ws => intro h;exact .pass (ih h)
    | split lo hi child lower upper childIH lowerIH upperIH =>
      cases ns with
      | nil => intro h;cases h
      | cons w ws =>
        rw [lookup]
        split
        next below => intro h;exact .lower below (lowerIH h)
        next ge =>
          split
          next above => intro h;exact .higher (Nat.le_of_not_lt ge) above (upperIH h)
          next le => intro h;exact .inside (Nat.le_of_not_lt ge) (Nat.le_of_not_lt le) (childIH h)
  · intro path
    induction path with
    | here => rfl
    | pass _ ih => exact ih
    | lower below _ ih => rw [lookup,ite_eq_left below];exact ih
    | higher ge above _ ih =>
      rw [lookup,ite_eq_right (Nat.not_lt_of_ge ge),ite_eq_left above];exact ih
    | inside ge le _ ih =>
      rw [lookup,ite_eq_right (Nat.not_lt_of_ge ge),ite_eq_right (Nat.not_lt_of_ge le)];exact ih

end JsProof.RegExp.Emoji
