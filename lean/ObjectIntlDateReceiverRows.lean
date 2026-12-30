import ObjectIntlDateReceiverMethods
import Test262NumberText

/-!
The diagnostic expression invokes the custom valueOf once. The subsequent Date method rejects its receiver without coercion. A genuine invalid Date, unlike a missing Date slot, immediately returns a string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateReceiver
open Values (Text Number)
open Options (ascii)
open Dates (World)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000

inductive Row where
  | undef | null | number | string | flag | method | nan | pos | neg
  deriving Lean.ToExpr, Repr, DecidableEq

def badReceivers : List Row := [.undef,.null,.number,.string,.flag,.method]
def badTimes : List Row := [.nan,.pos,.neg]
def five : Value := .primitive (.number (.ofNat 5))

def Row.value : Row → Value
  | .undef => .undef
  | .null => .primitive .null
  | .number => five
  | .string => .primitive (.text [53])
  | .flag => .primitive (.flag false)
  | .method => .object 1
  | .nan => .primitive (.number .nan)
  | .pos => .primitive (.number .posInfinity)
  | .neg => .primitive (.number .negInfinity)

def Row.primitive : Row → Value
  | .method => five
  | x => x.value

def Row.message : Row → Text
  | .undef => ascii "undefined"
  | .null => ascii "null"
  | .flag => ascii "false"
  | .nan => ascii "NaN"
  | .pos => ascii "Infinity"
  | .neg => ascii "-Infinity"
  | _ => [53]

def literal : Object :=
  {prototype:=some 0,properties:=[(Conversion.valueOfKey,.fresh (.object 2))]}
def before (n : Nat) : World Nat := ⟨⟨[{},literal,{}],n⟩,fun _ => none⟩
def after (n : Nat) (x : Row) := before (if x = .method then n+1 else n)

def codec : Strings.Codec := {Options.Range.codec with number:=Test262.NumberText.render}
def conversion : Conversion.Operations Nat where
  get h i k := get (fun _ _ _ w => (.typeError,w)) h i k (.object i) 2
  callable _ fn := decide (fn = .object 2)
  call h fn self args :=
    match fn,self,args with
    | .object 2,.object 1,[] => some (.normal five,{h with extra:=h.extra+1})
    | _,_,_ => none

structure Report (row : Row) : Prop where
  eval : ∀ n, Conversion.Exotic.Converts conversion 11 (before n).heap none row.value
    (.normal row.primitive,(after n row).heap)
  text : codec.asText row.primitive = some (.normal row.message)

theorem reported (row) : Report row := by
  refine ⟨fun n => Conversion.Exotic.run_iff.mp ?_,?_⟩
  · cases row <;> rfl
  · cases row <;> kernel_rfl

structure Wrong (x : Row) : Prop where
  message : Report x
  noSlot : ∀ n, (after n x).slot x.value = none
  failed : ∀ n m args k, run m (after n x) x.value args k = some (.typeError,after n x)

theorem wrong (row : Row) : Wrong row :=
  ⟨reported row,by intro n;cases row <;> rfl,
    fun n m args k => unbranded (by cases row <;> rfl) m args k⟩

structure Bad (x : Row) : Prop where
  message : Report x
  input : ∃ n : Number, x.value = .primitive (.number n) ∧ n.finiteUnits = none
  constructor : ∀ {S : Type} (w : World S) (sym proto) (ops : Conversion.Operations S),
    Dates.Argument.Steps ops sym w x.value (.normal .invalid,w.heap) ∧
    let s := allocated w proto .invalid
    w.extendsHeap s ∧ s.internal w.heap.nodes.length = some .invalid ∧
    ∀ m args k, run m s (.object w.heap.nodes.length) args k = some (.normal invalid,s)

theorem bad {x} {n : Number} (v : Row.value x = .primitive (.number n))
    (invalid : n.finiteUnits = none) : Bad x := by
  refine ⟨reported x,⟨n,v,invalid⟩,?_⟩
  intro S w sym proto ops
  have step := afterClip invalid w proto sym ops
  rw [v]
  exact ⟨step.1,step.2.2.2.2.1,stored ..,step.2.2.2.2.2⟩

theorem rejected : ∀ row ∈ badReceivers, Wrong row := fun x _ => wrong x

theorem clipped : ∀ row ∈ badTimes, Bad row := by
  intro row h
  rcases List.mem_cons.mp h with rfl|h
  · exact bad (n:=.nan) rfl rfl
  rcases List.mem_cons.mp h with rfl|h
  · exact bad (n:=.posInfinity) rfl rfl
  rcases List.mem_cons.mp h with rfl|h
  · exact bad (n:=.negInfinity) rfl rfl
  cases h

end JsProof.Objects.Intl.DateReceiver
