import Test262BinaryBig
import ObjectRelational

/-!
Operand conversion uses the compound-assignment rules with no writes.
The expression fragment can catch TypeError and RangeError by constructor.
A thrown user value, for which an identity would be needed, is unsupported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

abbrev Step := Option (Except Fault V × World)

def done (h : World) (v : V) : Step := some (.ok v,h)
def fail (h : World) (e : Fault) : Step := some (.error e,h)

def forward (first : Step) (next : V → World → Step) : Step :=
  match first with
  | none => none
  | some (.ok x,t) => next x t
  | some (.error e,t) => fail t e

inductive Then (first : Step) (next : V → World → Except Fault V × World → Prop) :
    Except Fault V × World → Prop where
  | abrupt : first = some (.error e,t) → Then first next (.error e,t)
  | normal : first = some (.ok x,t) → next x t out → Then first next out

theorem forward_iff {first : Step} {k : V → World → Step}
    {next : V → World → Except Fault V × World → Prop}
    (step : ∀ x t r, k x t = some r ↔ next x t r) :
    forward first k = some out ↔ Then first next out := by
  constructor
  · intro ok
    cases first with
    | none => cases ok
    | some p =>
      obtain ⟨c,t⟩ := p
      cases c with
      | ok x => exact .normal rfl ((step _ _ _).mp ok)
      | error e => cases ok; exact .abrupt rfl
  · intro deriv
    cases deriv with
    | abrupt h => rw [h]; rfl
    | normal h cont => rw [h]; exact (step _ _ _).mpr cont

def lift : Run → Step
  | some (.normal v,t) => done t v
  | some (.typeError,t) => fail t .typeError
  | _ => none

theorem lift_ok (run : Run) :
    lift run = some (.ok v,h) ↔ run = some (.normal v,h) := by
  constructor
  · intro ok
    cases run with
    | none => cases ok
    | some pair =>
      obtain ⟨v',t⟩ := pair
      cases v' <;> cases ok
      rfl
  · intro eq; rw [eq]; rfl

def toText : V → Option Text
  | .primitive (.big n) => some (BigIntRadix.render 10 n)
  | v => ObjectBox.text v

theorem render_big : toText (.primitive (.big n)) = some s ↔ BigIntRadix.Spells 10 n s := by
  change some (BigIntRadix.render 10 n) = _ ↔ _
  rw [Option.some.injEq,BigIntRadix.render_iff (by unfold BigIntRadix.Valid; decide : BigIntRadix.Valid 10)]

def concat (h : World) (x y : V) : Step :=
  match x,y with
  | .symbol _,_ | _,.symbol _ => fail h .typeError
  | _,_ => do
    let a ← toText x
    let b ← toText y
    done h (.primitive (.text (a ++ b)))

def primitive (op : Binary) (h : World) (x y : V) : Step :=
  match op,x,y with
  | .add,.primitive (.text _),_ | .add,_,.primitive (.text _) => concat h x y
  | _,.primitive (.big a),.primitive (.big b) =>
    (Big.run op a b).map fun r => (r.map (fun n => .primitive (.big n)),h)
  | _,_,_ => lift ((Compound.compute op x y).map fun r => (r,h))

def converted (op : Binary) (h : World) (v : V) : Step :=
  lift (Objects.Compound.convert Compound.arithmetic op h v)

def calculate (op : Binary) (h : World) (x y : V) : Step :=
  forward (converted op h x) fun a t =>
    forward (converted op t y) fun b u => primitive op u a b

def Calculated (op : Binary) (h : World) (x y : V) :=
  Then (converted op h x) fun a t =>
    Then (converted op t y) fun b u result => primitive op u a b = some result

theorem calculate_iff : calculate op h x y = some r ↔ Calculated op h x y r := by
  apply forward_iff
  intro a t out
  apply forward_iff
  intro b u result
  exact Iff.rfl

theorem calculation_order (ok : calculate op h x y = some (.ok v,u)) :
    ∃ a t b w,
      Objects.Compound.Converted Compound.arithmetic op h x (.normal a,t) ∧
      Objects.Compound.Converted Compound.arithmetic op t y (.normal b,w) ∧
      primitive op w a b = some (.ok v,u) := by
  cases calculate_iff.mp ok with
  | normal l cont =>
    cases cont with
    | normal r endStep =>
      exact ⟨_,_,_,_,Objects.Compound.convert_iff.mp ((lift_ok _).mp l),
        Objects.Compound.convert_iff.mp ((lift_ok _).mp r), endStep⟩

theorem left_error (stop : Objects.Compound.Converted Compound.arithmetic op h x (.typeError,t)) :
    calculate op h x y = fail t .typeError := by
  unfold calculate converted
  rw [Objects.Compound.convert_iff.mpr stop]
  rfl

end JsProof.Test262.BinaryScript
