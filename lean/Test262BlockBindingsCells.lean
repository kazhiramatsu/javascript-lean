import Test262BlockBindingsFrame

/-!
General shadowing and cell laws. Restoring an earlier lexical environment retains its live cell if an inner declaration consumed a fresh address. Neither lookup nor a comparison mutates the environment.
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

def bindValue (s : State) (d : Binder) (v : V) : State :=
  let t := s.push d
  {t with env := {t.env with memory := LexicalInit.initialized s.env.next d.fixed v t.env.memory}, log := .init d.name s.env.next v :: t.log}

theorem newly_bound (s : State) (d : Binder) :
    (s.push d).site d.name = some s.env.next ∧
    LexicalInit.lookup s.env.next (s.push d).env.memory = some ⟨d.fixed,.tdz⟩ ∧
    (s.push d).load d.name = none := by
  refine ⟨?_,?_,?_⟩
  · change AsyncNamedScope.get (select d.decl.name (EvalLexical.enter s.env d.decl).active) = _
    rw [(EvalLexical.shadows s.env d.decl).1]
    rfl
  · cases d with | mk x fixed => cases fixed <;> exact LexicalInit.reserved ..
  · rw [State.load]
    change (do
      let (.ok value,_) ← access s.strict (select d.decl.name (EvalLexical.enter s.env d.decl).active)
        .read (EvalLexical.enter s.env d.decl).memory | none
      pure value) = none
    rw [EvalLexical.temporal]
    rfl

theorem initialized (s : State) (d : Binder) (v : V) :
    (s.push d).init d.name v = some (bindValue s d v) := by
  have h := newly_bound s d
  have mem : install s.env.next v (s.push d).env.memory =
      some (LexicalInit.initialized s.env.next d.fixed v (s.push d).env.memory) := by
    rw [install,h.2.1]
    rfl
  exact repack h.1 (repack mem rfl)

theorem visible (s : State) (d : Binder) (v : V) :
    (bindValue s d v).load d.name = some v := by
  have current := LexicalInit.ready (newly_bound s d).1
    (LexicalInit.own s.env.next d.fixed v (s.push d).env.memory) s.strict
  exact repack current rfl

theorem retained {i : Nat} {s : State} {name : String} {old : V} {constant : Bool}
    (site : s.site name = some i)
    (ready : LexicalInit.lookup i s.env.memory = some ⟨constant,.initialized old⟩)
    (fresh : i < s.env.next) (d : Binder) (v : V) :
    (restore s (bindValue s d v)).load name = some old := by
  have mem : LexicalInit.lookup i (bindValue s d v).env.memory =
      some ⟨constant,.initialized old⟩ := by
    change LexicalInit.lookup i ((s.env.next, ⟨d.fixed,.initialized v⟩) ::
      (s.env.next, ⟨d.decl.kind.fixed,.tdz⟩) :: s.env.memory) = _
    exact (LexicalInit.other (Nat.ne_of_lt fresh) _ _).trans
      ((LexicalInit.other (Nat.ne_of_lt fresh) _ _).trans ready)
  exact repack (LexicalInit.ready site mem s.strict) rfl

theorem constant (s : State) (x : String) (v w : V) :
    (bindValue s ⟨x,true⟩ v).store x w = none := by
  have found := (newly_bound s ⟨x,true⟩).1
  have fault := LexicalInit.set_const found
    (LexicalInit.own s.env.next true v (s.push ⟨x,true⟩).env.memory) s.strict w
  rw [State.store]
  change (do
    let i ← (s.push ⟨x,true⟩).site x
    let (.ok _,m) ← access s.strict (select x (s.push ⟨x,true⟩).env.active) (.write w)
      (LexicalInit.initialized s.env.next true v (s.push ⟨x,true⟩).env.memory) | none
    let t := bindValue s ⟨x,true⟩ v
    pure {t with env := {t.env with memory := m}, log := .write x i w :: t.log}) = none
  rw [found,fault]
  rfl

theorem compared {s t x expected} (ok : State.compare s x expected = some t) :
    ∃ i, s.site x = some i ∧ s.load x = some expected ∧ t.env = s.env ∧
      t.log = .compared x i expected :: s.log := by
  obtain ⟨i,site,ok⟩ := unpack ok
  obtain ⟨v,read,ok⟩ := unpack ok
  obtain ⟨_,check,ok⟩ := unpack ok
  cases ok
  cases allowed check
  exact ⟨i,site,read,rfl,rfl⟩

end JsProof.Test262.BlockBindings
