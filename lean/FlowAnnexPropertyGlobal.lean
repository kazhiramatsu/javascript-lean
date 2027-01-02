import FlowAnnexEvalBindings
import FlowLinearIsolate
import Test262AnnexOverwriteGlobal

/-!
Reserve the ordinary global in the function heap and maintain its
mutable descriptor projection. The assumed realm contains no
interceptors for these keys. Definition and assignment have different
preconditions. In particular a fresh, extensible receiver admits Put.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexPropertyComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (Flags globalId realm)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u : State} {v : V} {strict undo : Bool} {flags : Flags}


open AnnexEvalComposition (globals lift_store declare declare_eq)

def global : Code State Unit :=
  (isolate AnnexOverwrite.base
    (GeneratorMetaComposition.fresh .plain AnnexOverwrite.initial)).bind fun result =>
      .write {globals := AnnexOverwrite.initial,functions := result.2} (.done ())

theorem global_eq (s : State) : store global s = some realm := rfl

theorem reservation (ran : Trace global {} () t) :
    t.functions.heap.node globalId = some t.globals ∧
    t.globals.own (key "f") = none ∧ t.globals.extensible = true := by
  rw [Trace,store_trace,global_eq,Option.some.injEq] at ran
  exact ran ▸ AnnexOverwrite.global_ready

def define (flags : Flags) (v : V) : Code State Unit :=
  globals.lift id <| update fun g => Properties.define g (key "f") (.full (flags.data v))

theorem define_eq (flags : Flags) (v : V) (s : State) :
    store (define flags v) s = AnnexOverwrite.define s flags v := by
  rw [define,lift_store,update_eq,AnnexOverwrite.define]
  dsimp only [globals,projection]
  cases Properties.define s.globals (key "f") (.full (flags.data v)) <;> rfl

theorem defined (ran : Trace (define flags v) s () t) :
    Properties.Applied s.globals (key "f") (.full (flags.data v)) t.globals ∧
    t.functions = s.functions ∧ t.locals = s.locals := by
  rw [Trace,store_trace,define_eq] at ran
  exact AnnexOverwrite.defined ran

def put (k : Key) (v : V) : Code Object Unit :=
  .read fun g => match g.own k with
    | some (.data _ true e c) => .write (g.put k (.data v true e c)) (.done ())
    | none => insist g.extensible (.write (g.put k (.fresh v)) (.done ()))
    | _ => .blocked "unsupported property assignment"

theorem put_eq (k : Key) (v : V) (g : Object) :
    store (put k v) g = LexicalDynamic.put g k v := by
  rw [put,store_read,LexicalDynamic.put]
  cases g.own k with
  | none => cases g.extensible <;> rfl
  | some d =>
    cases d with
    | data _ w => cases w <;> rfl
    | accessor => rfl

def assignVariable (k : Key) (deletable : Bool) (v : V) : Code State Unit :=
  globals.lift id ((declare k deletable).bind fun _ => put k v)

theorem assignVariable_eq (k : Key) (deletable : Bool) (v : V) (s : State) :
    store (assignVariable k deletable v) s = (do
      let a ← LexicalDynamic.declare s.globals k deletable
      let b ← LexicalDynamic.put a k v
      pure {s with globals := b} : Option State) := by
  rw [assignVariable,lift_store,store_then,declare_eq]
  dsimp only [globals,projection]
  cases LexicalDynamic.declare s.globals k deletable with
  | none => rfl
  | some a =>
    dsimp only [Bind.bind,Option.bind]
    rw [put_eq]
    cases LexicalDynamic.put a k v <;> rfl

end JsProof.Test262.AnnexPropertyComposition
