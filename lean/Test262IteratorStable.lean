import Test262IteratorStableTrace

/-!
The source-level judgment checks both scalar families independently.
Successful checks yield an actual callback-machine execution, an
ordered trace grounded in the current Data Block and the original
assertions for each query in the constructor loop.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)


structure Context where
  array : Bool
  views : Views
  functions : List Handler
  deriving Repr, Lean.ToExpr

def Query.scoped (q : Query) (c : Context) :=
  decide (q.isArray = c.array) && c.functions.any (fun f => decide (q.fn = f))

def Query.post (q : Query) (t : Trail State) :=
  match t.result with
  | .normal v => q.expected.accept q.method t.heap v
  | _ => false

def Query.accept (c : Context) (s : Buffer) (big : Bool) (q : Query) :=
  (q.run c.views s big).any q.post

def test (c : Context) (s : Buffer) (q : Query) :=
  q.scoped c && q.accept c s false && q.accept c s true

structure Ran (q : Query) (vs : Views) (s : Buffer) (big : Bool) (out : Trail State) : Prop where
  calls : ArrayCallback.Executes (q.ops vs s big) initial q.request out
  limit : out.events.length ≤ 8
  post : ∃ v, out.result = .normal v ∧ q.expected.Verified q.method out.heap v

structure Inspected (c : Context) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (q : Query) : Prop where
  image : Image e le s b
  declared : q.fn ∈ c.functions
  includes : q.isArray = c.array
  length : q.length c.views s = ((c.views.get q.view).record e b).length.getD 0
  execution : ∃ out, Ran q c.views s (format e).big out ∧
    ∀ ev, ev ∈ out.events → Seen q c.views s e le b ev

variable {q : Query} {vs : Views} {s : Buffer} {b : Block} {e : Element}
  {le big : Bool} {c : Context} {a : Bool} {p : Script} {out other : Trail State}

theorem running (ok : q.accept c s big = true) : ∃ t, Ran q c.views s big t := by
  rw [Query.accept] at ok
  cases run : q.run c.views s big with
  | none => rw [run] at ok;cases ok
  | some t =>
    rw [run] at ok
    change q.post t = true at ok
    rw [Query.post] at ok
    cases result : t.result with
    | typeError | throwValue => rw [result] at ok;cases ok
    | normal v =>
      rw [result] at ok
      obtain ⟨calls,bound⟩ := ArrayCallback.run_iff.mp run
      exact ⟨t,calls,bound,v,result,Expected.verified ok⟩

theorem Ran.unique (x : Ran q vs s big out) (y : Ran q vs s big other) :
    out = other := x.calls.deterministic y.calls

theorem inspected (image : Image e le s b) (ok : test c s q = true) :
    Inspected c e le s b q := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true,Query.scoped,Bool.and_eq_true,
    decide_eq_true_eq,bound_iff] at ok
  obtain ⟨⟨⟨mode,mem⟩,numeric⟩,bigint⟩ := ok
  have success : q.accept c s (format e).big = true := by
    cases (format e).big
    · exact numeric
    · exact bigint
  obtain ⟨t,run⟩ := running success
  exact ⟨image,mem,mode,captured q c.views image,t,run,
    fun _ event => seen image run.calls event⟩

def engine (c : Context) : Engine Query := ⟨test c,Inspected c,fun image ok => inspected image ok⟩

def context (a : Bool) (p : Script) : Context := ⟨a,p.setup.views,p.declarations⟩

def verify (a : Bool) (p : Script) := distinct p.declarations && p.passes (engine (context a p))

structure Passed (a : Bool) (p : Script) : Prop where
  unique : p.declarations.Nodup
  executed : Executed p (engine (context a p))

theorem sound (ok : verify a p = true) : Passed a p := by
  obtain ⟨decls,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨distinct_nodup decls,executes rest⟩

def Pass (a strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed a p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify a p = true) (mode : Bool) : Pass a mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.IteratorStable
