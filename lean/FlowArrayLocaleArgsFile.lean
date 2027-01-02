import FlowArrayLocaleArgsTable
import FlowTypedCtorNewData

/-! Execute all three argument-table traversals from the same root.
Both argument conventions are quantified over in the nullish loops.
Only the no-argument convention is used for the spy loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleArgsComposition
open ArrayLocaleElements.Args
open GeneratorMeta (V str ascii key)
open Values (Text)
open Objects (Object Heap)
open Flow.Linear (Code machine effect require require_eq)
open Flow.Effect (Implements)
open DataViewFlow (Trace)
variable {p : ArrayLocaleElements.Args.Program} {v : V} {args : List V} {t : Memory}
  {reply : Text} {r : Row} {kind : ArrayLocaleElements.Args.Kind} {intl : Bool} {k : Nat}
  {h : Heap Unit} {rows : List Row}
open TypedCtorNewComposition (expect)

def Rows (h : Heap Unit) (intl : Bool) (kind : ArrayLocaleElements.Args.Kind) :
    Nat → List Row → Prop
  | _,[] => True
  | k,r::rs => RowChecks h k r ∧ Expect intl r kind ∧ Rows h intl kind (k+2) rs

theorem rows_iff : Rows h intl kind k rows ↔ Loop h intl kind k rows := by
  induction rows generalizing k with
  | nil => exact ⟨fun _ => .done,fun _ => True.intro⟩
  | cons r tail ih =>
    rw [Rows,row_iff,expect_iff,ih]
    constructor
    · rintro ⟨row,hit,rest⟩; exact .next row hit rest
    · intro loop; cases loop with
      | next row hit rest => exact ⟨row,hit,rest⟩

theorem append {tail : List Row} :
    Rows h intl kind k (rows ++ tail) ↔
      Rows h intl kind k rows ∧ Rows h intl kind (k + rows.length * 2) tail := by
  induction rows generalizing k with
  | nil =>
    rw [List.nil_append,Rows,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨fun c => ⟨True.intro,c⟩,And.right⟩
  | cons r rows ih =>
    rw [List.cons_append,Rows,Rows,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm (rows.length*2) 2,←Nat.add_assoc]
    exact ⟨fun ⟨read,call,left,right⟩ => ⟨⟨read,call,left⟩,right⟩,
      fun ⟨⟨read,call,left⟩,right⟩ => ⟨read,call,left,right⟩⟩

def Checked (p : ArrayLocaleElements.Args.Program) :=
  Trace (expect (0 < p.rows.length)) () () () ∧
    Spread (table p.rows) 4 (references 5 p.rows) ∧
    (∀ intl, Rows (table p.rows) intl .undefined 5 p.rows) ∧
    (∀ intl, Rows (table p.rows) intl .null 5 p.rows) ∧
    Rows (table p.rows) false .callback 5 p.rows

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,TypedCtorNewComposition.expect_iff,spread_iff,rows_iff]
  exact ⟨fun ⟨live,calls,a,b,c⟩ =>
    ⟨live,calls,fun i => rows_iff.mp (a i),fun i => rows_iff.mp (b i),c⟩,
    fun ok => ⟨ok.active,ok.calls,fun i => rows_iff.mpr (ok.undefined i),
      fun i => rows_iff.mpr (ok.null i),ok.spy⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ ArrayLocaleElements.Args.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (ArrayLocaleElements.Args.passBoth bind comment lex read checked mode)

end JsProof.Test262.ArrayLocaleArgsComposition
