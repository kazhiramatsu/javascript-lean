import ObjectIntlNumberSpanOptions

/-!
ECMA-402 §§16.5.19–21. Separate the two endpoint fields, shared
separator, approximate form and the locale-specific collapse policy.
The two chosen policies are conditional implementation data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberSpan
open Options (ascii)
open Values (Text)
open Sign (part Parts Piece)

inductive Origin where
  | start | shared | finish
  deriving Lean.ToExpr, Repr, DecidableEq

def Origin.name : Origin → Text
  | .start => ascii "startRange"
  | .shared => ascii "shared"
  | .finish => ascii "endRange"

structure Item where
  kind : Text
  value : Text
  origin : Origin
  deriving Lean.ToExpr, Repr, DecidableEq

def mark (o : Origin) (ps : Parts) := ps.map fun (k,s) => Item.mk k s o

def numeralText (ps : Parts) := ps.flatMap Prod.snd
def render (ps : List Item) := ps.flatMap Item.value

def plus : Parts := [part "plusSign" [43]]
def usd : Parts := [part "currency" [36]]
def eur : Parts := [part "literal" [160],part "currency" [8364]]

def lead (l : Site) (p : Plan) : Parts :=
  (if p = .signed then plus else []) ++ if l = .us ∧ p ≠ .decimal then usd else []

def trail (l : Site) (p : Plan) : Parts :=
  if l = .portugal ∧ p ≠ .decimal then eur else []

def endpoint (l : Site) (p : Plan) (a : Parts) := lead l p ++ a ++ trail l p

def closeLead (_l : Site) (p : Plan) := decide (p = .signed)
def closeTail (l : Site) (p : Plan) := decide (l = .portugal ∧ p ≠ .decimal)
def first : Site → Plan → Nat
  | .us,.whole | .portugal,_ => 32
  | .us,_ => 8211
def rest : Site → Plan → Text
  | .us,.whole => [8211,32]
  | .portugal,_ => [45,32]
  | .us,_ => []

def separator (l : Site) (p : Plan) := Item.mk (ascii "literal") (first l p::rest l p) .shared

def pair (compact : Bool) (l : Site) (p : Plan) (a b : Parts) : List Item :=
  let x := compact && closeLead l p
  let y := compact && closeTail l p
  mark (if x then .shared else .start) (lead l p) ++ mark .start a ++
    mark .start (if y then [] else trail l p) ++ [separator l p] ++
    mark .finish (if x then [] else lead l p) ++ mark .finish b ++
    mark (if y then .shared else .finish) (trail l p)

def approx (l : Site) (p : Plan) (a : Parts) :=
  mark .shared (part "approximatelySign" [126] :: endpoint l p a)

def same (l : Site) (p : Plan) (a b : Parts) :=
  decide (numeralText (endpoint l p a) = numeralText (endpoint l p b))

def output (compact : Bool) (l : Site) (p : Plan) (a b : Parts) :=
  if same l p a b then approx l p a else pair compact l p a b

theorem shared {l p a b} (equal : same l p a b = true) :
    ∀ i ∈ output true l p a b, i.origin = .shared := by
  rw [output,ite_eq_left equal,approx,mark]
  generalize part "approximatelySign" [126] :: endpoint l p a = xs
  intro i h
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => rfl
    | tail _ mem => exact ih mem

end JsProof.Objects.Intl.NumberSpan
