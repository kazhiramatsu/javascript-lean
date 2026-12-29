import Test262DateExpr
import ObjectDateNumber

/-!
Date helper declarations are checked against calendar arithmetic and
TimeClip's endpoints. Only plain integers and the exact integral
scientific form d.dd e15 (without space) are admissible. The seven
characters of the latter must be immediately followed by a semicolon.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateConstants
open Objects Objects.Dates
open JsProof.Test262.Runtime (Tokens)
open GeneratorMeta (unpack)
open DateExpr (declare Declared)

def startOf (y : Int) := (Parts.makeDay {year := y,month := 0}) * dayMs

def order : DateExpr.Env := [
  ("date_1899_end",startOf 1900 - 1), ("date_1900_start",startOf 1900),
  ("date_1969_end",startOf 1970 - 1), ("date_1970_start",startOf 1970),
  ("date_1999_end",startOf 2000 - 1), ("date_2000_start",startOf 2000),
  ("date_2099_end",startOf 2100 - 1), ("date_2100_start",startOf 2100),
  ("start_of_time",-limit), ("end_of_time",limit)]
def expected := order.reverse

def declarations (env : DateExpr.Env) : List DateExpr.Decl :=
  env.map fun (x,n) => (x,⟨.literal n,[]⟩)
set_option maxHeartbeats 1600000 in
theorem initialized : Declared [] (declarations order) expected :=
  DateExpr.declared (by rfl)

def units (d : Char) := d.toNat - 48

def part (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  match cs with
  | '.'::a::b::'e'::'1'::'5'::';'::tail =>
    if digit c && digit a && digit b then
      let value := (100 * units c + 10 * units a + units b) * 10^13
      guard (value ≤ 9007199254740991)
      return (.symbol (.number value),';'::tail)
    else Runtime.Lex.read false line c cs
  | _ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    let (p,t) ← part line c cs
    return p.emit line (← scan n p.after t)

def entries : Nat → Tokens → Option DateExpr.Env
  | _,[] => some []
  | fuel+1,⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::t => do
    let (neg,t) := match t with
      | ⟨.minus,_⟩::u => (true,u)
      | _ => (false,t)
    let ⟨.number k,_⟩::⟨.semi,_⟩::u := t | none
    guard (!neg || k != 0)
    let value : Int := if neg then -(Int.ofNat k) else k
    return (x,value)::(← entries fuel u)
  | _,_ => none

def execute (source : String) : Option DateExpr.Env := do
  let ts ← scan (source.utf8ByteSize+1) false (bytes source)
  entries 10 ts

def check (source : String) := decide (execute source = some order)

def Ready (source : String) : Prop :=
  ∃ ts ds, scan (source.utf8ByteSize+1) false (bytes source) = some ts ∧
    entries 10 ts = some ds ∧ Declared [] (declarations ds) expected

theorem checked {source : String} (ok : check source = true) : Ready source := by
  unfold check at ok
  have run := of_decide_eq_true ok
  unfold execute at run
  obtain ⟨ts,lex,run⟩ := unpack run
  exact ⟨ts,order,lex,run,initialized⟩

theorem endpoint : (864 : Int) * 10^13 = limit ∧ limit.natAbs ≤ 2^53 := by decide

theorem representable {n : Int} (ok : exact n = true) :
    fromNumber (.ofInt n) = some (.finite n) := by
  apply from_exact
  have bounds := of_decide_eq_true ok
  cases n with
  | ofNat k =>
    exact Nat.le_trans (Int.ofNat_le.mp bounds.2) (by decide : 9007199254740991 ≤ 2^53)
  | negSucc k =>
    have lo : -Int.ofNat 9007199254740991 ≤ -Int.ofNat (k+1) := bounds.1
    exact Nat.le_trans (Int.ofNat_le.mp (Int.le_of_neg_le_neg lo)) (by decide)

end JsProof.Test262.DateConstants
