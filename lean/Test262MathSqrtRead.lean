import Test262MathSqrtLoop
import Test262Source

/-!
The proposal reader isolates the surrounding trivia and keeps every table line. Kernel proofs consume a balanced tree of individual row derivations and reconstruct the script including the complete loop and all line feeds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)
open JsProof.Objects
open ArrayJoin (item)
open Assign (indexKey lengthKey)

def opening := "const examples = ["
def loop := "for (let i = 0; i < examples.length; ++i) {"
def entry := "  const example = examples[i];"
def assertion := "  assert.sameValue(Math.sqrt(example[0]), example[1], \"Math.sqrt(\" + example[0] + \") is \" + example[1]);"

def sourceText (leading table trailing : String) :=
  leading ++ opening ++ "\n" ++ table ++ "\n];\n\n" ++ loop ++ "\n" ++
    entry ++ "\n" ++ assertion ++ "\n}" ++ trailing

structure Tokens where
  leading : String
  rows : List String
  trailing : String
  deriving Repr, Lean.ToExpr

def lines : List Char → String → List String → Option (List String)
  | [],s,xs => some ((s::xs).reverse)
  | '\n'::cs,s,xs => lines cs "" (s::xs)
  | c::cs,s,xs => if c.toNat < 128 then lines cs (s.push c) xs else none

def readRows (leading : String) : List String → List String → Option Tokens
  | "];"::""::a::b::c::"}"::tail,rev => do
    guard (a = loop && b = entry && c = assertion)
    let rest := tail.foldl (fun s t => s ++ "\n" ++ t) ""
    guard (headerOK rest)
    return ⟨leading,rev.reverse,rest⟩
  | x::xs,rev => readRows leading xs (x::rev)
  | [],_ => none

def readStart : List String → String → Option Tokens
  | [],_ => none
  | x::xs,leading =>
    if x = opening then
      if headerOK leading then readRows leading xs [] else none
    else readStart xs (leading ++ x ++ "\n")

def lex (body : String) : JsProof.Result Tokens :=
  match (lines (bytes body) "" []).bind (fun xs => readStart xs "") with
  | some ts => .ok ts
  | none => reject "math-sqrt" "unsupported table or loop"

def parse (ts : Tokens) : Option Program := ts.rows.mapM decode

def approved (rs : Program) :=
  (decide (0 < rs.length) && decide (rs.length ≤ Arrays.maxLength)) && rs.all Row.valid

theorem all_iff {rs : Program} : rs.all Row.valid = true ↔ ∀ r ∈ rs, Row.Correct r := by
  induction rs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true,Row.valid_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ x h
      cases h with
      | head => exact first
      | tail _ later => exact rest x later
    · exact fun h => ⟨h _ (.head _),fun x hx => h x (.tail _ hx)⟩

structure Runs (rs : Program) : Prop where
  used : 0 < rs.length
  bounded : rs.length ≤ Arrays.maxLength
  every : ∀ r ∈ rs, Row.Correct r
  loop : ∀ h : Memory, Loop (table h rs).2 (table h rs).1 rs.length 0 rs

theorem approved_iff : approved rs = true ↔ Runs rs := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,all_iff]
  exact ⟨fun ⟨⟨p,q⟩,h⟩ => ⟨p,q,h,fun heap => traversal heap q h⟩,
    fun ok => ⟨⟨ok.used,ok.bounded⟩,ok.every⟩⟩

end JsProof.Test262.MathSqrt
