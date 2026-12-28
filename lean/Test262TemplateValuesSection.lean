import Test262TemplateValuesUnit

/-!
One template component starts immediately after an opening backtick
or the closing brace of a substitution. A budget-independent relation
selects the first unescaped boundary and records both string values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

inductive Stop where
  | final | hole
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Piece where
  | stop (kind : Stop)
  | unit (head : Segment) (width : Nat)

def endMark : Char → Input → Option (Stop × Input)
  | '\u0060',cs => some (.final,cs)
  | '$','{'::cs => some (.hole,cs)
  | _,_ => none

def unit (c : Char) (cs : Input) : Option (Piece × Input) :=
  match endMark c cs with
  | some (k,rest) => some (.stop k,rest)
  | none => do
    let (head,width) ← character c cs
    guard head.valid
    pure (.unit head width,cs.drop width)

def sectionAt : Nat → Input → Option (Segment × Stop × Input)
  | 0,_ | _+1,[] => none
  | n+1,c::cs => do
    let (p,t) ← unit c cs
    match p with
    | .stop k => pure (.empty,k,t)
    | .unit a _ =>
      let (b,k,rest) ← sectionAt n t
      pure (a.append b,k,rest)

inductive Section : Input → Segment → Stop → Input → Prop where
  | final : Section ('\u0060'::cs) .empty .final cs
  | hole : Section ('$'::'{'::cs) .empty .hole cs
  | more : endMark c cs = none → character c cs = some (a,w) → a.valid = true →
      Section (cs.drop w) b k t → Section (c::cs) (a.append b) k t

theorem sound {n xs s k t} (ok : sectionAt n xs = some (s,k,t)) :
    Section xs s k t := by
  induction n generalizing xs s with
  | zero => cases ok
  | succ n ih =>
    cases xs with
    | nil => cases ok
    | cons c cs =>
      obtain ⟨⟨p,r⟩,part,next⟩ := unpack ok
      unfold unit at part
      split at part
      · rename_i kind rest mark
        cases part
        cases next
        unfold endMark at mark
        split at mark
        · cases mark; exact .final
        · cases mark; exact .hole
        · cases mark
      · rename_i mark
        obtain ⟨⟨a,w⟩,step,part⟩ := unpack part
        obtain ⟨_,valid,part⟩ := unpack part
        cases part
        obtain ⟨⟨b,stop,u⟩,tail,next⟩ := unpack next
        cases next
        exact .more mark step (allowed valid) (ih tail)

theorem Section.read {xs s k t} (scan : Section xs s k t) {n : Nat}
    (enough : xs.length ≤ n) : sectionAt n xs = some (s,k,t) := by
  induction scan generalizing n with
  | final | hole =>
    cases n with
    | zero => exact nomatch enough
    | succ _ => rfl
  | @more c cs a w b k t mark step valid _ ih =>
    cases n with
    | zero => exact nomatch enough
    | succ n =>
      have budget : (cs.drop w).length ≤ n := by
        rw [List.length_drop]
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_of_succ_le_succ enough)
      have here : unit c cs = some (.unit a w,cs.drop w) := by
        rw [unit,mark]
        exact repack step (repack (permit valid) rfl)
      exact repack here (repack (ih budget) rfl)

theorem Section.valid {xs s k t} (ok : Section xs s k t) : s.Valid := by
  induction ok with
  | final | hole => exact segment_valid (s := .empty) rfl
  | more _ _ guard _ ih => exact append_valid (segment_valid guard) ih

theorem Section.shorter {xs s k t} (ok : Section xs s k t) : t.length < xs.length := by
  induction ok with
  | final => exact Nat.lt_succ_self _
  | hole => exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  | @more c cs a w b k t _ _ _ _ ih =>
    rw [List.length_drop] at ih
    exact Nat.lt_trans ih (Nat.lt_succ_of_le (Nat.sub_le ..))

def sectionText (cs : Input) := sectionAt cs.length cs

theorem section_iff {cs s k t} : sectionText cs = some (s,k,t) ↔ Section cs s k t :=
  ⟨sound,fun read => read.read (Nat.le_refl _)⟩

theorem Section.unique {cs s k t a b u} (left : Section cs s k t) (right : Section cs a b u) :
    (s,k,t) = (a,b,u) :=
  Option.some.inj ((section_iff.mpr left).symm.trans (section_iff.mpr right))

end JsProof.Test262.TemplateValues
