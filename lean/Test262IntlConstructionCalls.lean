import Test262IntlConstructionSyntax
import Test262IntlConstructionFacts
import ObjectArrayCreate
import ValueDomain

/-!
testIntl.js visits the standard trio and each supported optional member. The selected realm has all six. The rejection proof is uniform over arbitrary argument values, receivers, heaps and continuations, including a freshly initialized receiver of the same constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstruction
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)

def roster : List Service :=
  [.collator,.number,.dateTime,.plural,.relative,.list]

def helperCalls := roster.all (fun s => fresh s .omitted)

def Argument.receiver : Argument → V
  | .undefinedThis => .undef
  | _ => .object root

def Argument.values (arrayId : ObjectId) : Argument → List V
  | .empty | .undefinedThis => []
  | .text x => [.primitive (.text x)]
  | .array _ => [.object arrayId]

theorem array_argument (x : Text) (proto : ObjectId) :
    Arrays.literal (some proto) [some (.primitive (.text x))] =
      some (Arrays.build (some proto) 1 [some (.primitive (.text x))]) := rfl

def gate (s : Service) (attempts : List Argument) (helper : Bool) :=
  s.requiresNew && !attempts.isEmpty &&
    read (initial s) ctor (key "call") (.object callId) &&
    (if helper then helperCalls else true)

structure Early (s : Service) (xs : List Argument) (helper : Bool) : Prop where
  nonempty : xs ≠ []
  kind : IntrinsicType.typeOf callable (.object ctor) = str "function"
  apply : access (initial s) ctor (key "call") (.object callId)
  calls : ∀ a ∈ xs, ∀ arrayId (h : Store),
    Intl.RejectsCall s ctor a.receiver (a.values arrayId) h
  universal : ∀ self args (h : Store), Intl.RejectsCall s ctor self args h
  rosterCalls : helper = true → ∀ owner ∈ roster, Constructed owner .omitted ∧
    ∀ i t, Proper owner .omitted (initial owner) i t → Intl.RejectsCall s ctor (.object i) [] t

theorem early {s xs helper} (ok : gate s xs helper = true) : Early s xs helper := by
  rw [gate,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have required := ok.1.1.1
  have uniform := Intl.no_initialization (S:=Unit) s required ctor
  refine ⟨?_,typeofCtor,reads ok.1.2,fun _ _ _ _ => uniform _ _ _,uniform,?_⟩
  · intro e
    subst xs
    cases ok.1.1.2
  · intro yes owner member
    have all := ok.2
    rw [yes,ite_eq_left rfl,helperCalls,Values.checked_all] at all
    exact ⟨constructed (all owner member),fun _ _ _ => uniform _ _ _⟩

end JsProof.Test262.IntlConstruction
