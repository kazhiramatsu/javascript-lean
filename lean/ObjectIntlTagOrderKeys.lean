import ObjectIntlTagOrderSort
import ObjectIntlLanguageIdParts

/-!
The parser separates attributes from key/type pairs. The key grammar
allows a digit only in the leading unit. A successful parse consumes
exactly the Unicode extension payload. Duplicate keys keep the first type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open LocaleOptions (typePart)

abbrev Parts := List Text

def span (p : Text → Bool) : Parts → Parts × Parts
  | [] => ([],[])
  | x::xs => if p x then
      let (ys,t) := span p xs
      (x::ys,t)
    else ([],x::xs)

structure Segment (p : Text → Bool) (xs block rest : Parts) : Prop where
  join : block ++ rest = xs
  valid : block.all p = true
  stopped : ∀ y ys, rest = y::ys → p y = false

theorem separated (p : Text → Bool) (xs : Parts) :
    Segment p xs (span p xs).1 (span p xs).2 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,by intro _ _ bad;cases bad⟩
  | cons x xs ih =>
    rw [span]
    split
    next ok =>
      refine ⟨?_,?_,ih.stopped⟩
      · exact congrArg (x :: ·) ih.join
      · change (x::(span p xs).1).all p = true
        rw [List.all_cons,ok,ih.valid];rfl
    next no =>
      refine ⟨rfl,rfl,?_⟩
      intro y ys equal
      cases equal
      exact Bool.eq_false_iff.mpr no

structure Keyword where
  name : Text
  values : Parts
  deriving Repr, DecidableEq, Lean.ToExpr

def Keyword.words (k : Keyword) := k.name :: k.values

def ukey : Text → Bool
  | [a,b] => Language.alphaNum a && Language.letter b
  | _ => false

def parseKeys : Nat → Parts → Option (List Keyword)
  | _,[] => some []
  | 0,_ => none
  | n+1,k::ks => do
    guard (ukey k)
    let (block,rest) := span typePart ks
    let next ← parseKeys n rest
    return ⟨k,block⟩::next

inductive Keys : Parts → List Keyword → Prop where
  | stop : Keys [] []
  | more : ukey k = true → Segment typePart ks block rest →
      Keys rest next → Keys (k::ks) (⟨k,block⟩::next)

theorem Keys.spelling {xs ks} (h : Keys xs ks) : ks.flatMap Keyword.words = xs := by
  induction h with
  | stop => rfl
  | more _ data _ ih =>
    rw [List.flatMap_cons,ih,Keyword.words,List.cons_append,data.join]

theorem parsed {n xs ks} (ok : parseKeys n xs = some ks) : Keys xs ks := by
  induction n generalizing xs ks with
  | zero => cases xs <;> cases ok; exact .stop
  | succ n ih =>
    cases xs with
    | nil => cases ok; exact .stop
    | cons k ks =>
      rw [parseKeys] at ok
      by_cases yes : ukey k = true
      · rw [show guard (ukey k = true) = some () from ite_eq_left yes] at ok
        dsimp only [Bind.bind,Option.bind] at ok
        cases eq : parseKeys n (span typePart ks).2 with
        | none => rw [eq] at ok;cases ok
        | some more =>
          rw [eq] at ok
          cases ok
          exact .more yes (separated ..) (ih eq)
      · rw [show guard (ukey k = true) = (none : Option Unit) from ite_eq_right yes] at ok
        cases ok

structure Unicode where
  attributes : Parts
  keywords : List Keyword
  deriving Repr, DecidableEq, Lean.ToExpr

def unicode (xs : Parts) : Option Unicode := do
  guard (xs ≠ [])
  let (attrs,rest) := span typePart xs
  let ks ← parseKeys rest.length rest
  return ⟨attrs,ks⟩

structure Unicode.Read (xs : Parts) (u : Unicode) : Prop where
  nonempty : xs ≠ []
  split : ∃ rest, Segment typePart xs u.attributes rest ∧ Keys rest u.keywords
  consumed : u.attributes ++ u.keywords.flatMap Keyword.words = xs

theorem read {xs u} (ok : unicode xs = some u) : Unicode.Read xs u := by
  rw [unicode] at ok
  by_cases present : xs ≠ []
  · rw [show guard (xs ≠ []) = some () from ite_eq_left present] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    cases eq : parseKeys (span typePart xs).2.length (span typePart xs).2 with
    | none => rw [eq] at ok;cases ok
    | some more =>
      rw [eq] at ok; cases ok
      have attrs := separated typePart xs
      have key := parsed eq
      exact ⟨present,⟨_,attrs,key⟩,by dsimp only;rw [key.spelling];exact attrs.join⟩
  · rw [show guard (xs ≠ []) = (none : Option Unit) from ite_eq_right present] at ok
    cases ok

def Unicode.sorted (u : Unicode) : Unicode :=
  ⟨sort id u.attributes, sort Keyword.name u.keywords⟩

theorem Unicode.canonical (u : Unicode) :
    Normal id u.attributes u.sorted.attributes ∧
    Normal Keyword.name u.keywords u.sorted.keywords ∧
    (u.sorted.keywords.map Keyword.name).Nodup :=
  ⟨normal ..,normal ..,noRepeatedKey _⟩

theorem Unicode.firstKey (u : Unicode) (k : Text) :
    lookup Keyword.name k u.sorted.keywords = lookup Keyword.name k u.keywords :=
  first ..

end JsProof.Objects.Intl.TagOrder
