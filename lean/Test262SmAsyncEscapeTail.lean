import Test262SmAsyncEscapeGlobals

/-!
The ordinary method sees the actual object receiver. The bare ordinary call receives the object as its sole argument. The same-looking final head creates an async arrow with a parameter named obj and never calls the preceding ordinary function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

/-- Every invoked body consists solely of a return of a numeric
literal. Track the effective this value and all actual arguments. -/
inductive Invoke (strict : Bool) (e : Endings) (h : World) : ObjectId → V → List V → V → Prop
  | method (found : h.node (i+1) = some methodFn) :
      Invoke strict e h (i+1) (.object i) [] (num e.method)
  | ordinaryCall (found : h.node i = some (ordinary i)) :
      Invoke strict e h i (if strict then .undef else .object 1) [arg] (num e.replacement)

def Endings.approved (e : Endings) :=
  decide (e.start = e.startExpected) && decide (e.method = e.methodExpected) &&
  decide (e.replacement = e.callExpected) && decide (e.finalKind = ascii "function")

def Wrote (s t : World) (x : Slot) (w : V) :=
  Set TryCatch.calls s 1 (key x.name) w (.object 1) 1 (.normal true,t)

def Observed (s : World) (x : Slot) (w : V) :=
  Get TryCatch.calls s 1 (key x.name) (.object 1) 1 (.normal w,s)

structure Tail (strict : Bool) (e : Endings) (h a b c d t : World) : Prop where
  bind : Wrote h a .current (num e.start)
  escaped : Observed a .current (num e.startExpected)
  literal : Wrote (withMethod a) b .obj (.object a.nodes.length)
  methodBase : Observed b .obj (.object a.nodes.length)
  get : Get TryCatch.calls b a.nodes.length (key "async") (.object a.nodes.length)
    1 (.normal (.object (a.nodes.length+1)),b)
  method : Invoke strict e b (a.nodes.length+1) (.object a.nodes.length) [] (num e.methodExpected)
  assign : Wrote (withFunction b) c .current (.object b.nodes.length)
  load : Observed c .current (.object b.nodes.length)
  argument : Observed c .obj (.object a.nodes.length)
  direct : Invoke strict e c b.nodes.length (if strict then .undef else .object 1)
    [.object a.nodes.length] (num e.callExpected)
  store : Wrote c d .result (num e.callExpected)
  returned : Observed d .result (num e.callExpected)
  create : Wrote (d.allocate arrowFn).2 t .arrow (.object d.nodes.length)
  value : Observed t .arrow (.object d.nodes.length)
  arrows : t.node d.nodes.length = some arrowFn
  kind : e.finalKind = ascii "function"
  final : Has t ⟨.object b.nodes.length,.object a.nodes.length,num e.callExpected,.object d.nodes.length⟩

theorem executes (ok : Has h {}) {e : Endings} (checked : e.approved = true) (strict) :
    ∃ a b c d t, Tail strict e h a b c d t := by
  rw [Endings.approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨start,method⟩,returned⟩,kind⟩ := checked
  let a := update h {} .current (num e.start)
  obtain ⟨bind,ha⟩ := ok.write .current (num e.start)
  let va := Cells.assign {} .current (num e.start)
  let b := update (withMethod a) va .obj (.object a.nodes.length)
  have holds : Has (withMethod a) va := ha.pair _ _
  obtain ⟨literal,hb⟩ := holds.write .obj (.object a.nodes.length)
  obtain ⟨get,lookup⟩ := method_lookup ha .obj (.object a.nodes.length)
  let vb := va.assign .obj (.object a.nodes.length)
  let c := update (withFunction b) vb .current (.object b.nodes.length)
  have has : Has (withFunction b) vb := hb.pair _ _
  obtain ⟨assignment,hc⟩ := has.write .current (.object b.nodes.length)
  have target := ordinary_lookup hb .current (.object b.nodes.length)
  let vc := vb.assign .current (.object b.nodes.length)
  let d := update c vc .result (num e.callExpected)
  obtain ⟨store,hd⟩ := hc.write .result (num e.callExpected)
  let vd := vc.assign .result (num e.callExpected)
  have new : Has (d.allocate arrowFn).2 vd := Heap.allocate_preserves hd _
  obtain ⟨arrow,ht⟩ := new.write .arrow (.object d.nodes.length)
  exact ⟨a,b,c,d,_,bind,by rw [←start];exact ha.read .current,
    literal,hb.read .obj,get,by rw [←method];exact .method lookup,assignment,
    hc.read .current,hc.read .obj,by rw [←returned];exact .ordinaryCall target,
    store,hd.read .result,arrow,ht.read .arrow,arrow_lookup hd _ _,kind,ht⟩

end JsProof.Test262.SmAsyncEscape
