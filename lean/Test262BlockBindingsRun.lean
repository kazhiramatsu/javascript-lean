import Test262BlockBindingsClosure

/-!
Blocks, closures, statement lists, catch and finally. An unsupported operation or a failed required assertion returns none. Thrown values are real modeled exits, never a fallback on a failed operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

inductive Exit where
  | normal
  | thrown (value : V)
  | returned (value : V)
  | jump (continuing : Bool) (label : String)

def Exit.isNormal : Exit → Bool
  | .normal => true
  | _ => false

def Exit.error : Exit → Option V
  | .thrown v => some v
  | _ => none

def Exit.update (prior cleanup : Exit) :=
  if cleanup.isNormal then prior else cleanup

inductive Op where
  | skip
  | init (name : String) (rhs : Expr)
  | write (name : String) (rhs : Expr)
  | check (name : String) (v : Literal)
  | fail
  | allocate
  | publish
  | raise (value : Literal)
  | ret (expr : Expr)
  | jump (continuing : Bool) (label : String)
  deriving Lean.ToExpr

def primitive (s : State) : Op → Option (Exit × State)
  | .skip => some (.normal,s)
  | .init name rhs => do pure (.normal,← s.init name (← rhs.eval s))
  | .write name rhs => do pure (.normal,← s.store name (← rhs.eval s))
  | .check name v => do pure (.normal,← s.compare name v.val)
  | .fail => none
  | .allocate => do pure (.normal,← s.saveFunction)
  | .publish => do pure (.normal,← s.copy)
  | .raise v => some (.thrown v.val,s)
  | .ret expr => do
    let v ← expr.eval s
    pure (.returned v,{s with log := .returned v :: s.log})
  | .jump cont label => some (.jump cont label,s)

inductive Cmd where
  | step (op : Op)
  | seq (a b : Cmd)
  | scope (ds : List Binder) (body : Cmd)
  | handle (name : String) (protectedBody handler : Cmd)
  | cleanup (prior body : Cmd)
  | call (body : Cmd)
  deriving Lean.ToExpr

def catcher (s : State) (x : String) (v : V) : State :=
  let t := bindValue s ⟨x,false⟩ v
  {t with log := .caught x v :: t.log}

def run : Cmd → State → Option (Exit × State)
  | .step op, s => primitive s op
  | .seq a b, s => do
    let (c,t) ← run a s
    if c.isNormal then run b t else pure (c,t)
  | .scope ds body, s => do
    let (c,t) ← run body (s.openBlock ds)
    pure (c,restore s t)
  | .handle x body handler, s => do
    let (prior,t) ← run body s
    match prior.error with
    | none => pure (prior,t)
    | some v => do
      let (c,u) ← run handler (catcher t x v)
      pure (c,restore t u)
  | .cleanup body handler, s => do
    let (prior,t) ← run body s
    let (c,u) ← run handler t
    pure (prior.update c,u)
  | .call body, s => do
    let t ← s.capture
    let (.normal,u) ← run body t | none
    pure (.normal,restore s u)

inductive Exec : Cmd → State → Exit → State → Prop where
  | step (ok : primitive s op = some (c,t)) : Exec (.step op) s c t
  | next (left : Exec a s p t) (normal : p.isNormal = true) (right : Exec b t c u) :
    Exec (.seq a b) s c u
  | stop (left : Exec a s c t) (abrupt : c.isNormal = false) :
    Exec (.seq a b) s c t
  | scope (body : Exec a (s.openBlock ds) c t) :
    Exec (.scope ds a) s c (restore s t)
  | caught (body : Exec a s p t) (thrown : p.error = some v)
      (handler : Exec b (catcher t x v) c u) :
    Exec (.handle x a b) s c (restore t u)
  | noCatch (body : Exec a s p t) (other : p.error = none) :
    Exec (.handle x a b) s p t
  | cleanup (body : Exec a s p t) (handler : Exec b t c u) :
    Exec (.cleanup a b) s (p.update c) u
  | call (loaded : State.capture s = some t) (body : Exec a t .normal u) :
    Exec (.call a) s .normal (restore s u)

theorem exec_sound {a s c t} (ok : run a s = some (c,t)) : Exec a s c t := by
  induction a generalizing s c t with
  | step op => exact .step ok
  | seq a b ha hb =>
    rw [run] at ok
    obtain ⟨⟨p,u⟩,first,ok⟩ := unpack ok
    dsimp only at ok
    cases h : p.isNormal with
    | false =>
      rw [h,ite_eq_right (by decide : false ≠ true)] at ok
      cases ok
      exact .stop (ha first) h
    | true =>
      rw [ite_eq_left h] at ok
      exact .next (ha first) h (hb ok)
  | scope ds body ih =>
    rw [run] at ok
    obtain ⟨⟨d,u⟩,done,ok⟩ := unpack ok
    cases ok
    exact .scope (ih done)
  | handle x a b ha hb =>
    rw [run] at ok
    obtain ⟨⟨p,u⟩,first,ok⟩ := unpack ok
    dsimp only at ok
    cases h : p.error with
    | none =>
      rw [h] at ok
      cases ok
      exact .noCatch (ha first) h
    | some v =>
      rw [h] at ok
      obtain ⟨⟨d,w⟩,second,ok⟩ := unpack ok
      cases ok
      exact .caught (ha first) h (hb second)
  | cleanup a b ha hb =>
    rw [run] at ok
    obtain ⟨⟨p,u⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨q,w⟩,second,ok⟩ := unpack ok
    cases ok
    exact .cleanup (ha first) (hb second)
  | call body ih =>
    rw [run] at ok
    obtain ⟨u,captured,ok⟩ := unpack ok
    obtain ⟨⟨p,w⟩,done,ok⟩ := unpack ok
    cases p <;> cases ok
    exact .call captured (ih done)

theorem Exec.run_eq {a s c t} (ok : Exec a s c t) : run a s = some (c,t) := by
  induction ok with
  | step ok => exact ok
  | next _ norm _ left right =>
    rw [run]
    refine repack left ?_
    dsimp only
    rw [ite_eq_left norm]
    exact right
  | stop _ abrupt left =>
    rw [run]
    refine repack left ?_
    dsimp only
    rw [abrupt]
    rfl
  | scope _ body => exact repack body rfl
  | caught _ thrown _ body handler =>
    rw [run]
    refine repack body ?_
    dsimp only
    rw [thrown]
    exact repack handler rfl
  | noCatch _ other body =>
    rw [run]
    refine repack body ?_
    dsimp only
    rw [other]
    rfl
  | cleanup _ _ body handler => exact repack body (repack handler rfl)
  | call captured _ body => exact repack captured (repack body rfl)

theorem run_iff {a s c t} : run a s = some (c,t) ↔ Exec a s c t :=
  ⟨exec_sound,Exec.run_eq⟩

theorem Exec.deterministic {a s c d t u} (left : Exec a s c t) (right : Exec a s d u) :
    c = d ∧ t = u := Prod.mk.inj (Option.some.inj (left.run_eq.symm.trans right.run_eq))

end JsProof.Test262.BlockBindings
