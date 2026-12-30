import Test262IntlArrayInvokeTable

/-!
The ECMA-402 path passes a pair to Invoke. A method on a fresh receiver receives its own this value and a newly allocated rest array. The body checks its expected list before returning. A singleton wrapper contributes no locale-specific separator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayInvoke
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V ascii str)
open ArrayLocaleElements.Args (labelKey parameters)
open ArrayJoin.Dense (array)
def wrap (h : Store) (v : V) := (h.allocate (array id [v])).2
def rest (h : Store) (args : List V) := (h.allocate (array id args)).2
def method (m : Nat) := ({} : Object).put labelKey (.fresh (.object m))

def observer (i m : Nat) (expected : List V) : Invocation.Operations Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  get h j k v := Objects.get (fun _ _ _ u => (.typeError,u)) h j k v 2
  callable _ j := decide (j = m)
  call h j self args := do
    guard (j = m ∧ self = .object i ∧ args = expected)
    return (.normal (str "ok"),rest h args)

def ops (v : V) (a i m : Nat) (expected : List V) : TypedArrays.Locale.Ops Unit where
  base := ArrayJoin.Dense.base (array id [v]) a
  invoke h x args := Invocation.invoke (observer i m expected) h x labelKey args
  text h x := do
    let .primitive (.text s) := x | none
    return (.normal s,h)

def Seen (v : V) (a i m : Nat) (expected args : List V) (h u : Store) (reply : Text) :=
  ∀ sep, ArrayLocale.Ran (ops v a i m expected) h (.object a) sep args (.normal reply,u) 1

variable {a i m : Nat} {h u : Store} {expected args : List V} {v : V}

theorem measured :
    ArrayJoin.measure ((ops v a i m expected).adapt args) h a = some (.normal 1,h) := by
  have got : (ops v a i m expected).base.get h a Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat 1))),h) := by
    change ArrayJoin.Dense.fetch _ _ _ _ _ = _
    rw [ArrayJoin.Dense.fetch,guard,ite_eq_left rfl];rfl
  rw [ArrayJoin.length_read (ops:=(ops v a i m expected).adapt args) got]
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (.ofNat 1))),h) = _
  rw [ArraySearch.length_nat (by decide)]

theorem observed {reply : Text}
    (hit : ArrayJoin.element ((ops v a i m expected).adapt args) h v = some (.normal reply,u))
    (fits : reply.length ≤ 9007199254740991) : Seen v a i m expected args h u reply := by
  intro sep
  have picks : ArrayJoin.Picks ((ops v a i m expected).adapt args) a h 0 [reply] u :=
    .more (t:=h) (u:=u)
      (ArrayJoin.Dense.indexed id (xs:=[v]) (i:=0) (x:=v) (show 1 ≤ Arrays.maxLength by decide) rfl a h)
      hit .done
  exact ArrayLocale.from_pieces (sep:=sep) measured picks fits

theorem called (node : h.node i = some (method m)) (same : args = expected) :
    Invocation.Invoked (observer i m expected) h (.object i) labelKey args
      (.normal (str "ok"),rest h args) := by
  refine .method (t:=h) (fn:=.object m) (.property (i:=i) rfl ?_) (.called ?_ ?_)
  · exact Objects.get_iff.mp ⟨some ⟨i,.fresh (.object m)⟩,.own node (Object.own_put _ _ _),.data⟩
  · exact decide_eq_true rfl
  · dsimp only [observer]
    rw [guard,ite_eq_left (show m = m ∧ (.object i : V) = .object i ∧ args = expected from ⟨rfl,rfl,same⟩)]
    rfl

theorem returned (a : Nat) (node : h.node i = some (method m)) (same : args = expected) :
    Seen (.object i) a i m expected args h (rest h args) (ascii "ok") := by
  refine observed ?_ (by decide)
  change Outcome.after (Invocation.invoke (observer i m expected) h (.object i) labelKey args)
    (fun x t => (ops (.object i) a i m expected).text t x) = _
  rw [Invocation.invoke_iff.mpr (called node same)]
  rfl
end JsProof.Test262.IntlArrayInvoke
