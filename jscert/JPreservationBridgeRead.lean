import JPreservationBridgeSyntax

/-!
Invert the existing Test262 parser's output, checking the original
sequence of tokens as well. A failed recognition makes no claim about
the source. The dependent results certify every successful translation.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)


abbrev Image {α β : Type} (f : α → β) (x : β) := {a // x = f a}

def constant : (v : Scalar) → Option (Image Constant.value v)
  | .null => some ⟨.null,rfl⟩
  | .bool b => some ⟨.boolean b,rfl⟩
  | .num n => some ⟨.number n,rfl⟩
  | .text u =>
    if h : u.all (fun n => n < 65536) = true ∧ u.length ≤ 9007199254740991 then
      have ok : Values.Text.Valid u := fun n mem =>
        of_decide_eq_true (List.all_eq_true.mp h.1 n mem)
      some ⟨.string u ⟨ok,h.2⟩,rfl⟩
    else none
  | .undef => none

def arm : (xs : List Statement) → Option (Image values xs)
  | [] => some ⟨[],rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let rest ← arm xs
    return ⟨a.val :: rest.val,by (conv => lhs; rw [a.property,rest.property]); rfl⟩
  | _ => none

def braced : (x : Statement) → Option (Image statements x)
  | .block xs => do
    let a ← arm xs
    return ⟨a.val,congrArg Statement.block a.property⟩
  | _ => none

def ending : (xs : List Statement) →
    Option (Image (fun a => values a ++ [Statement.jump (.stop none)]) xs)
  | [.jump (.stop none)] => some ⟨[],rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let rest ← ending xs
    return ⟨a.val :: rest.val,by (conv => lhs; rw [a.property,rest.property]); rfl⟩
  | _ => none

def possible : (x : Option Statement) → Option (Image (Option.map statements) x)
  | none => some ⟨none,rfl⟩
  | some y => do
    let a ← braced y
    return ⟨some a.val,congrArg some a.property⟩

def alternative : (x : Statement) → Option (Image (fun z : Option Arm => (z.map statements).getD .blank) x)
  | .blank => some ⟨none,rfl⟩
  | x => do
    let a ← braced x
    return ⟨some a.val,a.property⟩

def construct (key : Binder) : (x : Statement) → Option (Image Construct.statement x)
  | .choose (.literal (.bool b)) yes no => do
    let h ← braced yes
    let f ← alternative no
    return ⟨.choice b h.val f.val,by (conv => lhs; rw [h.property,f.property]); rfl⟩
  | .loop .none (.literal (.bool false)) .none body => do
    let a ← braced body
    return ⟨.idle a.val,by (conv => lhs; rw [a.property]); rfl⟩
  | .loop .none (.literal (.bool true)) .none (.block xs) => do
    let a ← ending xs
    return ⟨.stop a.val,by (conv => lhs; rw [a.property]); rfl⟩
  | .attempt body none (some after) => do
    let x ← braced body
    let y ← braced after
    return ⟨.protect x.val y.val,by (conv => lhs; rw [x.property,y.property]); rfl⟩
  | .attempt (.block [.raise v]) (some body) after => do
    let r ← constant v
    let h ← braced body
    let f ← possible after
    return ⟨.caught r.val key h.val f.val,by (conv => lhs; rw [r.property,h.property,f.property]); rfl⟩
  | .attempt body (some handler) after => do
    let a ← braced body
    let h ← braced handler
    let f ← possible after
    return ⟨.skipped a.val key h.val f.val,by (conv => lhs; rw [a.property,h.property,f.property]); rfl⟩
  | _ => none

def inspect (key : Binder) : (s : Completions.Flow.Script) →
    Option (Image (fun pair : Constant × Construct => pair.2.flow pair.1) s)
  | ⟨[],.none,.block [.value v,x]⟩ => do
    let a ← constant v
    let p ← construct key x
    return ⟨(a.val,p.val),by (conv => lhs; rw [a.property,p.property]); rfl⟩
  | _ => none

def keyOf (ts : Completions.Tokens) :=
  if ts.any (fun t => decide (t.lexeme = .word "err")) then Binder.err else Binder.e

def translate (strict : Bool) (src : Values.Text) : Option (Constant × Construct) := do
  let ts ← Completions.nested src
  let view ← Completions.Flow.read false strict ts
  let pair ← inspect (keyOf ts) view
  guard (ts.map Runtime.Token.lexeme = pair.val.2.source pair.val.1)
  return pair.val

theorem translated {strict src prior p}
    (ok : translate strict src = some (prior,p)) : Shared strict src prior p := by
  unfold translate at ok
  obtain ⟨ts,scan,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,read,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,eq⟩ := GeneratorMeta.unpack ok
  have same : pair.val = (prior,p) := Option.some.inj eq
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scan,exactTokens,read.trans (congrArg some tree)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
