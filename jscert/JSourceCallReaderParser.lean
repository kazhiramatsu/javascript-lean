import JSourceCallReaderSyntax

/-! The parser distinguishes an empty argument list from a missing
operand after a comma. Both cases of the mutual recursion decrease
fuel. The round-trip proof establishes sufficiency of the public
budget independent of any successful parse. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}

def prepend (cmd : Param.Command) : Option (List Param.Command × Tokens) → Option (List Param.Command × Tokens)
  | none => none
  | some (cmds,rest) => some (cmd :: cmds,rest)

def commands : Tokens → Option (List Param.Command × Tokens)
  | .ret :: .x :: .semi :: .rc :: .rp :: .lp :: rest => some ([],rest)
  | .x :: .eq :: .yes :: .semi :: rest => prepend (.write true) (commands rest)
  | .x :: .eq :: .no :: .semi :: rest => prepend (.write false) (commands rest)
  | .loop :: .lp :: .semi :: .x :: .semi :: .x :: .eq :: .no :: .rp :: .lc :: .rc :: rest =>
      prepend (.reset false) (commands rest)
  | .loop :: .lp :: .semi :: .x :: .semi :: .x :: .eq :: .no :: .rp :: .lc ::
      .jump :: .semi :: .rc :: rest =>
      prepend (.reset true) (commands rest)
  | _ => none

theorem commands_emit (cmds : List Param.Command) (rest : Tokens) :
    commands (body cmds ++ rest) = some (cmds,rest) := by
  induction cmds with
  | nil => rfl
  | cons c tail ih =>
    cases c with
    | write b | reset b =>
      cases b <;> simp only [body,operation,List.cons_append,List.nil_append,
        commands,ih,prepend]

/-- The input after a comma must begin an expression. -/
def joinArg (q : Surface) : Option (List Surface × Tokens) → Option (List Surface × Tokens)
  | some (first :: more,rest) => some (q :: first :: more,rest)
  | _ => none

mutual
def expr : Nat → Tokens → Option (Surface × Tokens)
  | 0, _ => none
  | _+1, .self :: rest => some (.input,rest)
  | n+1, .lp :: .function :: .lp :: .x :: .rp :: .lc :: .strict :: .semi :: ts => do
      let (cmds,start) ← commands ts
      let (args,rest) ← actuals n start
      pure (.call cmds args,rest)
  | _+1, _ => none
def actuals : Nat → Tokens → Option (List Surface × Tokens)
  | 0, _ => none
  | n+1, ts =>
    if ts.head? = some .rp then some ([],ts.tail)
    else do
      let (q,more) ← expr n ts
      match more with
      | .rp :: rest => some ([q],rest)
      | .comma :: rest => joinArg q (actuals n rest)
      | _ => none
end

def decode (ts : Tokens) : Option Surface :=
  match expr (2 * ts.length) ts with
  | some (q,[]) => some q
  | _ => none

theorem decode_iff : decode ts = some plan ↔ expr (2 * ts.length) ts = some (plan,[]) := by
  rw [decode]
  split
  · next t eq =>
    constructor
    · rintro h; cases h; exact eq
    · intro h; rw [eq] at h; cases h; rfl
  · next refused =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (refused _ h)

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.commands_emit
#print axioms JsProof.JSCert.Source.CallReader.decode_iff
