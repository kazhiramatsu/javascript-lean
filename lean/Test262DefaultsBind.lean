import Test262DefaultsEnvironment

/-!
Left-to-right IteratorBindingInitialization for an ordinary argument
list. Passing undefined and exhausting the list have the same effect.
An initialized parameter shadows the corresponding global. An abrupt
initializer leaves previous changes in place and skips all later ones.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

def supplied : List Item → Item
  | [] => .undef
  | x :: _ => x

def Formal.choose (p : Formal) (arg : Item) (e : Env) : Option (Effect Item) :=
  match p.init with
  | none => some (.value arg,e)
  | some initial =>
    if arg = .undef then initial.eval e else some (.value arg,e)

inductive Chosen (p : Formal) (e : Env) : Item → Status Item → Env → Prop where
  | raw : p.init = none → Chosen p e d (.value d) e
  | provided : d ≠ .undef → Chosen p e d (.value d) e
  | defaulted : p.init = some expr → expr.eval e = some (v,next) →
      Chosen p e .undef v next

theorem chosen {p : Formal} {d e v next}
    (ok : p.choose d e = some (v,next)) : Chosen p e d v next := by
  rw [Formal.choose] at ok
  cases init : p.init with
  | none => rw [init] at ok; cases ok; exact .raw init
  | some expr =>
    rw [init] at ok
    change (if d = .undef then expr.eval e else some (Status.value d,e)) = some (v,next) at ok
    split at ok
    · rename_i empty
      cases empty
      exact .defaulted init ok
    · rename_i nonempty
      cases ok
      exact .provided nonempty

theorem nonundefined {p : Formal} {d} (present : d ≠ .undef) (e : Env) :
    p.choose d e = some (.value d,e) := by
  rw [Formal.choose]
  cases p.init with
  | none => rfl
  | some expr => exact ite_eq_right present

theorem defaulted {p : Formal} {expr} (init : p.init = some expr) (e : Env) :
    p.choose .undef e = expr.eval e := by
  rw [Formal.choose,init]
  exact ite_eq_left rfl

def bindArgs (e : Env) : List Formal → List Item → Option (Effect Unit)
  | [], _ => some (.value (),e)
  | p :: rest, args => do
    let (status,next) ← p.choose (supplied args) e
    match status with
    | .raised reason => return (.raised reason,next)
    | .value d => bindArgs (next.bind p.name d) rest args.tail

inductive Bound : Env → List Formal → List Item → Status Unit → Env → Prop where
  | done : Bound e [] args (.value ()) e
  | stop : Chosen p e (supplied args) (.raised kind) after →
      Bound e (p :: rest) args (.raised kind) after
  | next : Chosen p e (supplied args) (.value d) after →
      Bound (after.bind p.name d) rest args.tail status final →
      Bound e (p :: rest) args status final

theorem bound {e ps args status final}
    (ok : bindArgs e ps args = some (status,final)) : Bound e ps args status final := by
  induction ps generalizing e args with
  | nil => cases ok; exact .done
  | cons p rest ih =>
    rw [bindArgs] at ok
    obtain ⟨⟨result,next⟩,selected,ok⟩ := splitBind ok
    cases result with
    | raised kind => cases ok; exact .stop (chosen selected)
    | value d => exact .next (chosen selected) (ih ok)

theorem omitted (e : Env) (params : List Formal) :
    bindArgs e params [] = bindArgs e params [.undef] := by
  cases params <;> rfl

theorem head_present (e : Env) (p : Formal) (ps : List Formal) {v : Item} (vs)
    (provided : v ≠ .undef) :
    bindArgs e (p::ps) (v::vs) = bindArgs (e.bind p.name v) ps vs := by
  rw [bindArgs,supplied,nonundefined provided]
  rfl

theorem aborts_before_tail {p : Formal} {init e kind after} (defaultExpr : p.init = some init)
    (failed : init.eval e = some (.raised kind,after)) (rest : List Formal) (tail) :
    bindArgs e (p::rest) (.undef::tail) = some (.raised kind,after) := by
  rw [bindArgs,supplied,defaulted defaultExpr,failed]
  rfl

-- Missing globals do not count. Every ReferenceError comes from an
-- uninitialized local cell. The only harness throw is the explicit IIFE.
def RaisedBy (e : Env) (kind : Expected) (init : Initializer) : Prop :=
  match kind,init with
  | .reference,.atom (.localRef name)
  | .reference,.increment name => e.cell name = some none
  | .harness,.throwHarness => True
  | _,_ => False

theorem Initializer.raised {expr : Initializer} {e kind after}
    (ok : expr.eval e = some (.raised kind,after)) :
    RaisedBy e kind expr ∧ after = e := by
  cases expr with
  | throwHarness => cases ok; exact ⟨trivial,rfl⟩
  | atom x =>
    cases x with
    | constant d => cases ok
    | localRef name =>
      rw [Initializer.eval,Input.eval,Env.read] at ok
      cases current : e.cell name with
      | none => rw [current] at ok; cases ok
      | some slot =>
        rw [current] at ok
        cases slot with
        | some v => cases ok
        | none => cases ok; exact ⟨current,rfl⟩
  | increment name =>
    rw [Initializer.eval,Env.bump,Env.read] at ok
    cases current : e.cell name with
    | none => rw [current] at ok; cases ok
    | some slot =>
      rw [current] at ok
      cases slot with
      | none => cases ok; exact ⟨current,rfl⟩
      | some d =>
        cases d with
        | num n =>
          change (if n < 9007199254740991 then
            some (Status.value (Item.num (n+1)),e.write name (.num (n+1))) else none) =
            some (.raised kind,after) at ok
          split at ok <;> cases ok
        | _ => cases ok

theorem Chosen.raised {p e d why after} (h : Chosen p e d (.raised why) after) :
    d = .undef ∧ after = e ∧ ∃ init, p.init = some init ∧ RaisedBy e why init := by
  cases h with
  | defaulted found ran =>
    obtain ⟨cause,same⟩ := Initializer.raised ran
    exact ⟨rfl,same,_,found,cause⟩

theorem Bound.failure_at {e ps args why after}
    (ok : Bound e ps args (.raised why) after) :
    ∃ before p rest init, ps = before ++ p :: rest ∧
      Bound e before args (.value ()) after ∧ supplied (args.drop before.length) = .undef ∧
      p.init = some init ∧ RaisedBy after why init := by
  generalize statusEq : Status.raised (α := Unit) why = status at ok
  induction ok with
  | done => cases statusEq
  | @stop p e args kind after rest selected =>
    cases statusEq
    obtain ⟨absent,same,expr,found,cause⟩ := selected.raised
    cases same
    exact ⟨[],p,rest,expr,rfl,.done,absent,found,cause⟩
  | @next p e args d mid rest status final selected more ih =>
    obtain ⟨before,q,tail,init,split,prior,absent,decl,cause⟩ := ih statusEq
    cases split
    exact ⟨p :: before,q,tail,init,rfl,.next selected prior,
      by cases args with | nil => rfl | cons _ _ => exact absent,decl,cause⟩

theorem self_reference (name : String) (gs : Globals) (rest : List Formal) :
    let p : Formal := ⟨name,some (.atom (.localRef name))⟩
    let e := Env.enter gs (p::rest)
    bindArgs e (p::rest) [] = some (.raised .reference,e) := by
  intro p e
  have unbound : e.read name = some (.raised .reference) := initial_tdz (ps := p::rest) (.head _) gs
  rw [omitted]
  apply aborts_before_tail (p := p) (init := .atom (.localRef name)) rfl
  rw [Initializer.eval,Input.eval,unbound]
  rfl

theorem later_reference (x y : String) (gs : Globals) (rest : List Formal) :
    let p : Formal := ⟨x,some (.atom (.localRef y))⟩
    let e := Env.enter gs (p::⟨y,none⟩::rest)
    bindArgs e (p::⟨y,none⟩::rest) [] = some (.raised .reference,e) := by
  intro p e
  have unbound : e.read y = some (.raised .reference) :=
    initial_tdz (ps := p::⟨y,none⟩::rest) (.tail _ (.head _)) gs
  rw [omitted]
  apply aborts_before_tail (p := p) (init := .atom (.localRef y)) rfl
  rw [Initializer.eval,Input.eval,unbound]
  rfl
end JsProof.Test262.Defaults
