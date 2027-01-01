import JTBridge
namespace JsProof.JSCert.Typed.ReferenceTry
open Concrete
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

def value (b : Bool) := literalValue (boolLiteral b)
def raised (b : Bool) := F.res_throw_1 (value b)
def out (s : State) (b : Bool) := F.out_ter_2 s (raised b)
def statement (b : Bool) := F.stat_throw_1 (F.expr_literal_1 (boolLiteral b))
def finalizer := F.Some_1 (statement false)
def program := F.stat_try_3 (statement true) F.None_0 finalizer
def middle (s : State) := F.stat_try_1_3 (out s true) F.None_0 finalizer
def last (s : State) := F.stat_try_5_2 (raised true) (out s false)

theorem throwLiteral (cfg : Input) (s : State) (c : Context) (b : Bool) :
    Derives cfg (.stat s c (statement b) (out s b)) := by
  let l := boolLiteral b
  let v := value b
  let e := F.expr_literal_1 l
  let reply := F.ret_2 s v
  have ev := Derives.red_expr_literal (cfg := cfg) s c l v rfl
  have get := Derives.red_spec_ref_get_value_value (cfg := cfg) s c v
  have next := Derives.red_spec_expr_get_value_1 s s c v reply get
  have expr := Derives.red_spec_expr_get_value s c e (finish s v) reply ev next
  exact Derives.red_stat_throw s c e (out s b) reply expr (Derives.red_stat_throw_1 s s c v)

theorem rawThrow (b : Bool) : (raised b).val = result "throw" (flag b) := by
  change op {} "res_throw" [op {} "resvalue_value"
    [op {} "value_prim" [op {} "convert_literal_to_prim" [T.node "literal_bool" [flag b]]]]] = _
  have step : op {} "convert_literal_to_prim" [.node "literal_bool" [flag b]] = flag b := by
    simp only [op,T.ok,flag,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have cast (k : String) (mem : k = "value_prim" ∨ k = "resvalue_value") :
      op {} k [flag b] = flag b := by
    rcases mem with rfl|rfl <;>
      simp only [op,T.ok,flag,List.all_cons,List.all_nil,Bool.and_true] <;> rfl
  rw [step,cast _ (.inl rfl),cast _ (.inr rfl)]
  simp only [op,T.ok,flag,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

theorem goodThrow (b : Bool) : (raised b).val.ok = true := by
  rw [rawThrow]
  simp [result,atom,T.ok,flag,asVal,emptyLab]

theorem typeThrow : F.res_type_1 (raised true) = F.restype_throw_0 := by
  apply Subtype.ext
  change op {} "res_type" [(raised true).val] = _
  simp only [op,goodThrow,List.all_cons,List.all_nil,Bool.and_true]
  rw [rawThrow]
  rfl

theorem goodFinal : finalizer.val.ok = true := by
  have good1 : (F.expr_literal_1 (boolLiteral false)).val =
      T.node "expr_literal" [T.node "literal_bool" [flag false]] := by
    change op {} "expr_literal" [T.node "literal_bool" [flag false]] = _
    simp only [op,T.ok,flag,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have good2 : (statement false).val =
      T.node "stat_throw" [.node "expr_literal" [.node "literal_bool" [flag false]]] := by
    change op {} "stat_throw" [(F.expr_literal_1 (boolLiteral false)).val] = _
    rw [good1]
    simp only [op,T.ok,flag,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  have step : finalizer.val = present (statement false).val := by
    change op {} "Some" [(statement false).val] = _
    rw [good2]
    simp only [op,T.ok,flag,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  rw [step,good2]
  simp [present,flag,T.ok]

theorem rawOut (s : State) (ok : s.val.ok = true) (b : Bool) :
    (out s b).val = T.node "out_ter" [s.val,result "throw" (flag b)] := by
  change op {} "out_ter" [s.val,(raised b).val] = _
  rw [rawThrow]
  have good : (result "throw" (flag b)).ok = true := by simp [result,atom,T.ok,flag,asVal,emptyLab]
  simp only [op,ok,good,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

theorem goodOut (s : State) (ok : s.val.ok = true) (b : Bool) : (out s b).val.ok = true := by
  rw [rawOut s ok]
  simp [T.ok,ok,result,flag,asVal,atom,emptyLab]

theorem mayAbort (s : State) (ok : s.val.ok = true) (b : Bool) :
    holds (F.abort_1 (out s b)) := by
  change op {} "abort" [(out s b).val] = yes
  have good := goodOut s ok b
  simp only [op,good,List.all_cons,List.all_nil,Bool.and_true]
  rw [rawOut s ok]
  rfl

def extracted (x : E .t_ext_stat) (o : Outcome) : Prop :=
  F.out_of_ext_stat_1 x = F.Some_1 o ∧ ¬ holds (F.abort_intercepted_stat_1 x)

theorem extraction (x : E .t_ext_stat) (o : Outcome)
    (hx : x.val.ok = true) (ho : o.val.ok = true)
    (atX : outAt x.val = present o.val) (skip : caught x.val = false) :
    extracted x o := by
  constructor
  · apply Subtype.ext
    change op {} "out_of_ext_stat" [x.val] = op {} "Some" [o.val]
    simp only [op,hx,ho,List.all_cons,List.all_nil,Bool.and_true]
    exact atX
  · change ¬ op {} "abort_intercepted_stat" [x.val] = yes
    simp only [op,hx,List.all_cons,List.all_nil,Bool.and_true]
    change ¬ flag (caught x.val) = yes
    rw [skip]
    intro impossible
    cases impossible

theorem middleForm (s : State) (ok : s.val.ok = true) :
    (middle s).val = T.node "stat_try_1" [(out s true).val,absent,finalizer.val] := by
  have outOk := goodOut s ok true
  change op {} "stat_try_1" [(out s true).val,absent,finalizer.val] = _
  have good := goodFinal
  have absentOk : absent.ok = true := by simp [absent,atom,T.ok]
  simp only [op,outOk,absentOk,good,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

theorem middleExtract (s : State) (ok : s.val.ok = true) :
    extracted (middle s) (out s true) := by
  have outOk := goodOut s ok true
  have form := middleForm s ok
  apply extraction _ _ _ outOk
  · rw [form]; rfl
  · rw [form,rawOut s ok]; rfl
  · rw [form]; simp [T.ok,outOk,goodFinal,absent,atom]

theorem lastForm (s : State) (ok : s.val.ok = true) :
    (last s).val = T.node "stat_try_5" [(raised true).val,(out s false).val] := by
  have outOk := goodOut s ok false
  change op {} "stat_try_5" [(raised true).val,(out s false).val] = _
  have good := goodThrow true
  simp only [op,outOk,good,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

theorem lastExtract (s : State) (ok : s.val.ok = true) :
    extracted (last s) (out s false) := by
  have outOk := goodOut s ok false
  have form := lastForm s ok
  apply extraction _ _ _ outOk
  · rw [form]; rfl
  · rw [form]; rfl
  · rw [form]; simp [T.ok,outOk,goodThrow]

theorem overlap (cfg : Input) (s : State) (c : Context) (ok : s.val.ok = true) :
    Derives cfg (.stat s c program (out s true)) ∧
    Derives cfg (.stat s c program (out s false)) ∧
    (out s true).val ≠ (out s false).val := by
  refine ⟨?_,?_,?_⟩
  · have h := middleExtract s ok
    exact Derives.red_stat_try s c _ _ _ _ _ (throwLiteral cfg s c true)
      (Derives.red_stat_abort s c (middle s) _ h.1 (mayAbort s ok true) h.2)
  · have h := lastExtract s ok
    apply Derives.red_stat_try s c _ _ _ _ _ (throwLiteral cfg s c true)
    apply Derives.red_stat_try_1_throw_no_catch s s c (raised true) finalizer _ typeThrow
    apply Derives.red_stat_try_4_finally s c _ _ _ _ (throwLiteral cfg s c false)
    exact Derives.red_stat_abort s c (last s) _ h.1 (mayAbort s ok false) h.2
  · rw [rawOut s ok,rawOut s ok]
    intro bad; cases bad

end JsProof.JSCert.Typed.ReferenceTry
