import ObjectIntlEmptyOptionsPoison
import ObjectIntlEmptyOptionsNested
import ObjectIntlCanonicalList
import ObjectIntlCanonicalResult

/-!
The three argument lists and their observed defaults. Omission and an
explicit undefined both use a fresh null-prototype bag. The line-break
check uses HasOwnProperty only, since ordinary Get can reach a getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EmptyOptions
open Options (ascii field)
open Options.Record (string)
open Snapshot (Family Payload Returned afterwards output returned)
variable {S : Type}

inductive Arguments where
  | none | empty | explicit
  deriving Lean.ToExpr, Repr, DecidableEq

def Arguments.items (ref : ObjectId) : Arguments → List Value
  | .none => []
  | .empty => [.object ref]
  | .explicit => [.object ref,.undef]

def argument : List Value → Value
  | _::v::_ => v
  | _ => .undef

def stage (h : Heap S) (array : ObjectId) : Arguments → Heap S
  | .none => h
  | _ => (h.allocate (Canonical.output array [])).2

structure ArgumentList (h : Heap S) (array : ObjectId) (a : Arguments) : Prop where
  empty : a ≠ .none → Arrays.literal (some array) [] = some (Canonical.output array []) ∧
    ∀ call, Get call (stage h array a) h.nodes.length Assign.lengthKey (.object h.nodes.length)
      1 (.normal (.primitive (.number (.ofNat 0))),stage h array a)
  locales : Canonical.Selected [] [] []
  absent : argument (a.items h.nodes.length) = .undef

theorem arguments (h : Heap S) (array : ObjectId) (a : Arguments) : ArgumentList h array a := by
  refine ⟨?_,.done,by cases a <;> rfl⟩
  intro test
  have n : (stage h array a).node h.nodes.length = some (Canonical.output array []) := by
    cases a with
    | none => exact False.elim (test rfl)
    | _ => exact h.node_allocate _
  exact ⟨rfl,fun _ => ⟨some ⟨_,.data _ true false false⟩,.own n rfl,.data⟩⟩

inductive Observed (call : Calls S) (h : Heap S) (i : ObjectId) : Options.Record.Results → Prop where
  | done : Observed call h i []
  | step : Get call h i (field k) (.object i) 2 (.normal (string v),h) →
      Observed call h i xs → Observed call h i ((k,v)::xs)

theorem observed (h : Heap S) (call : Calls S) (d : Payload) (f : Family) :
    Observed call (afterwards f false d h) h.nodes.length (f.slots false) := by
  have n : (afterwards f false d h).node h.nodes.length = some (output f false d) := h.node_allocate _
  cases f with
  | list | relative =>
    exact .step ⟨some ⟨_,.fresh _⟩,.own n rfl,.data⟩
      (.step ⟨some ⟨_,.fresh _⟩,.own n rfl,.data⟩ .done)
  | segmenter => exact .step ⟨some ⟨_,.fresh _⟩,.own n rfl,.data⟩ .done

structure Prepared (f : Family) (h : Heap S) (d : Payload) : Prop where
  options : Clean f.service h
  schedule : Options.names f.service = "localeMatcher" :: f.extra ++ f.fields
  matcher : ∀ call, Loaded f.service call h ["localeMatcher"] [("localeMatcher",ascii "best fit")]
  defaults : ∀ call, Loaded f.service call h f.fields (f.slots false)
  extra : f = .relative → Inner (fresh h) d.numbers

theorem prepared (f : Family) (h : Heap S) (d : Payload) : Prepared f h d :=
  ⟨clean (by cases f <;> intro bad <;> cases bad) _,(Snapshot.load f false).schedule,
    fun call => loaded call h (by cases f <;> kernel_rfl),
    fun call => loaded call h (by cases f <;> kernel_rfl),fun _ => inner _ _⟩

structure Resolved (f : Family) (h : Heap S) (d : Payload) (slots : Slots) (i : ObjectId) : Prop where
  enters : Returned f false d (register slots i f.service) i h
  projected : ∀ call, Observed call (afterwards f false d h) h.nodes.length (f.slots false)
  absent : f = .segmenter → (output f false d).own (field "lineBreakStyle") = none

theorem resolve (f : Family) (h : Heap S) (d : Payload) (slots : Slots) (i : ObjectId) :
    Resolved f h d slots i := by
  have brand : register slots i f.service i f.service.name = true := initialized_here _ _ _
  refine ⟨returned _ _ _ brand _,fun call => observed h call d f,?_⟩
  intro eq
  cases eq
  rfl

end JsProof.Objects.Intl.EmptyOptions
