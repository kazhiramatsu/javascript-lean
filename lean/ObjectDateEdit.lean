import ObjectDateRead

/-!
An unsuccessful calculation is distinct from returning NaN without a
write. On an invalid date, setFullYear starts from time +0. The year
is used directly without the constructor's 0–99 adjustment. The other
calendar setters keep every intervening effect of argument conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

def Field.arity : Field → Nat
  | .day => 0
  | .date | .milliseconds => 1
  | .month | .seconds => 2
  | .minutes | .fullYear => 3
  | .hours => 4

def Parts.replace (p : Parts) (x : Int) (xs : List Int) : Field → Parts
  | .date => {p with day := x}
  | .day => p
  | .fullYear => {p with year := x, month := (xs.drop 0).head?.getD p.month, day := (xs.drop 1).head?.getD p.day}
  | .month => {p with month := x, day := (xs.drop 0).head?.getD p.day}
  | .hours => {p with
      hour := x, minute := (xs.drop 0).head?.getD p.minute
      second := (xs.drop 1).head?.getD p.second, ms := (xs.drop 2).head?.getD p.ms}
  | .minutes => {p with minute := x, second := (xs.drop 0).head?.getD p.second, ms := (xs.drop 1).head?.getD p.ms}
  | .seconds => {p with second := x, ms := (xs.drop 0).head?.getD p.ms}
  | .milliseconds => {p with ms := x}

inductive Edit where
  | leave
  | store (e : Epoch)
  deriving Repr, DecidableEq, Lean.ToExpr

def integers : List Epoch → Option (List Int)
  | [] => some []
  | .finite n::xs => (integers xs).map (n::·)
  | .invalid::_ => none

def change (f : Field) (base : Int) (args : List Epoch) : Option Edit := do
  guard (!args.isEmpty && decide (args.length ≤ f.arity))
  let p ← decompose base
  match integers args with
  | none => return .store .invalid
  | some [] => none
  | some (v::vs) => return .store (← (p.replace v vs f).make)

def edit : Method → Epoch → List Epoch → Option Edit
  | .setTime,_,[.finite n] => if exact n then some (.store (Epoch.clip n)) else none
  | .setTime,_,[.invalid] => some (.store .invalid)
  | .set _ .day,_,_ => none
  | .set _ .fullYear,.invalid,args => change .fullYear 0 args
  | .set _ _,.invalid,_ => some .leave
  | .set _ f,.finite n,args => change f n args
  | _,_,_ => none

def World.put (w : World S) (i : ObjectId) (e : Epoch) : World S :=
  {w with internal := fun j => if j = i then some e else w.internal j}

theorem World.put_here (w : World S) (i : ObjectId) (e : Epoch) :
    (w.put i e).internal i = some e := by
  change (if i = i then some e else _) = _
  rw [ite_eq_left rfl]

theorem World.put_other (w : World S) {i j : ObjectId} (ne : j ≠ i) (e : Epoch) :
    (w.put i e).internal j = w.internal j := by
  change (if j = i then some e else _) = _
  rw [ite_eq_right ne]

def Edit.result : Edit → Epoch
  | .leave => .invalid
  | .store e => e

def Edit.after (w : World S) (i : ObjectId) : Edit → World S
  | .leave => w
  | .store e => w.put i e

theorem Edit.frame (a : Edit) (w : World S) (i : ObjectId) :
    (a.after w i).heap = w.heap ∧
    (∀ j, j ≠ i → (a.after w i).internal j = w.internal j) ∧
    (a.after w i).internal i = (match a with
      | .leave => w.internal i
      | .store e => some e) := by
  cases a with
  | leave => exact ⟨rfl,fun _ _ => rfl,rfl⟩
  | store e => exact ⟨rfl,fun _ ne => w.put_other ne _,w.put_here _ _⟩

end JsProof.Objects.Dates
