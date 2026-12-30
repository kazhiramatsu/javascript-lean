import Test262SmSuperRefusalRead

/-!
Both the non-writable base and a conflicting own descriptor refuse [[Set]]. The result is independent of every potential user callback. Strictness changes only the completion, with the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRefusal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

def action (strict : Bool) (home self : Nat) (field : String) (v : V) :=
  SuperRef.assignment hooks strict home (constant (.object self))
    (constant (str field)) (constant v)
def result (strict : Bool) (h : Store) (v : V) : Outcome Unit V :=
  if strict then (.typeError,h) else (.normal v,h)

structure Fails (h : Store) (home recv : Nat) (field : String) (v : V) : Prop where
  ref : SuperRef.resolve home (constant (.object recv)) (constant (str field)) h =
    some (.normal (SmSuperAbsent.reference field (.object recv)),h)
  refusal : ∀ call : Calls Unit,
    Set call h 0 (key field) v (.object recv) h.nodes.length (.normal false,h)
  eval : ∀ strict, Assignment.Executes (action strict home recv field v) h (result strict h v)

theorem refuses {h : Store} {home recv : Nat} {o : Object} {field : String} {v : V}
    (found : h.node home = some o) (linked : o.prototype = some 0)
    (set : ∀ call : Calls Unit,
      Set call h 0 (key field) v (.object recv) h.nodes.length (.normal false,h)) :
    Fails h home recv field v := by
  let p := SmSuperAbsent.reference field (.object recv)
  have ref : SuperRef.resolve home (constant (.object recv)) (constant (str field)) h =
      some (.normal p,h) :=
    SuperRef.resolved.mpr ⟨h,o,rfl,rfl,found,congrArg Prototypes.encode linked.symm⟩
  have put (s : Bool) : SuperRef.put hooks s h p v =
      some (Compound.setResult s (.normal false,h)) :=
    SuperRef.put_iff.mpr (.normal (x:=0) (t:=h) rfl
      (.normal (x:=key field) (t:=h) rfl ⟨_,set deny,rfl⟩))
  refine ⟨ref,set,?_⟩
  intro strict
  cases strict with
  | false => exact Assignment.normal_iff.mpr ⟨p,h,h,ref,rfl,put false⟩
  | true => exact .normal (x:=p) (t:=h) ref (.normal (x:=v) (t:=h) rfl (.failed (t:=h) (put true)))

theorem Fails.strict {h home recv field v} (e : Fails h home recv field v) :
    Assignment.run (action true home recv field v) h = some (.typeError,h) :=
  Assignment.run_iff.mpr (e.eval true)

theorem Fails.sloppy {h home recv field v} (e : Fails h home recv field v) :
    Assignment.run (action false home recv field v) h = some (.normal v,h) :=
  Assignment.run_iff.mpr (e.eval false)

theorem readonly {h : Store} {home recv : Nat} {o r : Object} {field : String} {v old : V}
    {config enum : Bool}
    (found : h.node home = some o) (linked : o.prototype = some 0)
    (root : h.node 0 = some r) (blocked : r.own (key field) = some (.data old false enum config)) :
    Fails h home recv field v :=
  refuses found linked (fun _ =>
    ⟨_,Search.mono (.own (n:=0) root blocked) (Heap.node_lt root),.readonly⟩)

theorem conflict {h : Store} {home recv : Nat} {o : Object} {field : String} {v : V}
    (found : h.node home = some o) (linked : o.prototype = some 0)
    (root : h.node 0 = some FunctionNew.root) (absent : FunctionNew.root.own (key field) = none)
    (blocked : WriteData h (key field) v (.object recv) (.normal false,h)) :
    Fails h home recv field v :=
  refuses found linked (fun _ => ⟨none,Search.mono (.missing (n:=0) root absent rfl)
      (Heap.node_lt root),.absent blocked⟩)

end JsProof.Test262.SmSuperRefusal
