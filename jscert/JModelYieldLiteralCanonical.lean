import JModelYieldLiteralFile

/-!
The executable checker and every successful checked source have a VM witness with all metadata preserved. This also gives uniqueness of the reported values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralClient
open Test262 Objects
open GeneratorMeta (V key flag)
open YieldLiteral (Memory Form)
open Flow (Runs)
open Flow.Linear (Code machine effect)

open GeneratorMeta (unpack repack)

theorem stepped_iff {s t : YieldLiteral.State} {x : V} {i : ObjectId} :
    YieldLiteral.Stepped s x i t ↔ YieldLiteral.next s x = some (i,t) := by
  refine ⟨?_,YieldLiteral.stepped⟩
  rintro ⟨read,run⟩
  have resumed := GeneratorPause.observed_iff.mpr ((GeneratorPause.resumed_iff _).mp run)
  rw [YieldLiteral.next,decide_eq_true (read_iff.mpr read),resumed]
  rfl

theorem viewed_iff {m : Memory} {i : ObjectId} {b v : V} :
    YieldLiteral.Fields m i b v ↔ YieldLiteral.fields m i = some (b,v) := by
  refine ⟨?_,YieldLiteral.viewed⟩
  rintro ⟨f,g⟩
  rw [YieldLiteral.fields,read_iff.mpr f,read_iff.mpr g]
  rfl

variable {p : YieldLiteral.Plan} {vs : List V}

theorem canonical :
    (∃ u, Report p none vs u) ↔ YieldLiteral.execute p = some vs := by
  constructor
  · rintro ⟨_,trace⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,d,e,rfl⟩ := report_iff.mp trace
    have check := Flow.Linear.runs_iff.mp (normal.mp c)
    rw [examine_eq] at check
    exact repack (stepped_iff.mp a) (repack (viewed_iff.mp b)
      (repack check (repack (stepped_iff.mp d) (repack (viewed_iff.mp e) rfl))))
  · intro ok
    obtain ⟨⟨_,_⟩,a,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,b,ok⟩ := unpack ok
    obtain ⟨⟨y,m⟩,c,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,d,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,e,ok⟩ := unpack ok
    cases ok
    rw [← examine_eq] at c
    exact ⟨_,report_iff.mpr ⟨_,_,_,_,y,m,_,_,_,stepped_iff.mpr a,viewed_iff.mpr b,
      normal.mpr (Flow.Linear.runs_iff.mpr c),stepped_iff.mpr d,viewed_iff.mpr e,rfl⟩⟩

theorem unique {u t : YieldLiteral.State} {other : List V}
    (a : Report p none vs u) (b : Report p none other t) : vs = other :=
  Option.some.inj ((canonical.mp ⟨_,a⟩).symm.trans (canonical.mp ⟨_,b⟩))

theorem verify_iff {q : YieldLiteral.Program} :
    YieldLiteral.verify q = true ↔ ∃ u, Report q.plan none (YieldLiteral.answers q) u := by
  rw [YieldLiteral.verify,decide_eq_true_iff,canonical]

theorem checked {W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String} :
    (∃ ts q, LexedWith YieldLiteral.lexAll strict src ts ∧ YieldLiteral.parse ts = some q ∧
      YieldLiteral.verify q = true) ↔
    Accepted sys w YieldLiteral.lexAll YieldLiteral.parse strict src
      (fun q => ∃ u, Report q.plan none (YieldLiteral.answers q) u) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl verify_iff)

end JsProof.JSCert.Registered.LiteralClient
