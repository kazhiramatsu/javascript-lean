import Test262SmAsyncConstructCreate

/-!
Full Script bridge for inherited AsyncFunction, prototype and length, the anonymous witness and every constructed value. No generated function is invoked or awaited by the admitted script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def first := next initial "f1" 0
def second := next first "" 0

def approved (p : Program) :=
  decide (p.title = ascii "AsyncFunction") && decide (p.arity = 1) && p.rows.all Build.approved

structure Runs (p : Program) : Prop where
  captured : Record initial first "f1" 0 initial.nodes.length
  back : Get TryCatch.calls first initial.nodes.length (key "constructor")
    (.object initial.nodes.length) 2 (.normal (.object ctor),first)
  prototype : Get TryCatch.calls first ctor (key "prototype") (.object ctor) 1
    (.normal (.object proto),first)
  title : p.title = ascii "AsyncFunction"
  arity : p.arity = 1
  nameRead : Get TryCatch.calls first ctor (key "name") (.object ctor) 1
    (.normal (.primitive (.text p.title)),first)
  lengthRead : Get TryCatch.calls first ctor (key "length") (.object ctor) 1
    (.normal (num p.arity),first)
  witness : Record first second "" 0 first.nodes.length
  constructorRead : Get TryCatch.calls second proto (key "constructor") (.object proto) 1
    (.normal (.object ctor),second)
  invokes : ∃ t, Executed p.rows second t ∧ t.nodes.length = initial.nodes.length+2+p.rows.length ∧
    t.node initial.nodes.length = some (closure "f1" 0)

theorem approved_iff : approved p = true ↔ Runs p := by
  have a : Ready first := roots.after _ _
  have b : Ready second := a.after _ _
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    executes_iff b]
  constructor
  · rintro ⟨⟨title,arity⟩,t,run⟩
    have firstFn := roots.allocate "f1" 0
    have other := a.allocate "" 0
    obtain ⟨_,_,_,_,nameRead,lengthRead,protoRead,_⟩ := a.graph
    exact ⟨firstFn,firstFn.2.2.2.2.2.2.2.1,protoRead,title,arity,by rw [title];exact nameRead,
      by rw [arity];exact lengthRead,other,b.graph.2.2.2.2.2.2.2,t,run,run.size,
      run.frame (other.frame.2.2 _ _ firstFn.2.2.1)⟩
  · intro ok
    obtain ⟨t,run,_⟩ := ok.invokes
    exact ⟨⟨ok.title,ok.arity⟩,t,run⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmAsyncConstruct
