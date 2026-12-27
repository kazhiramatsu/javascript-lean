import Test262DataViewBrand


namespace JsProof.Objects.DataViews
#print axioms JsProof.Objects.DataViews.Format.bounds
#print axioms JsProof.Objects.DataViews.read_iff
#print axioms JsProof.Objects.DataViews.size_iff
#print axioms JsProof.Objects.DataViews.fixed_size
#print axioms JsProof.Objects.DataViews.tracking_size
#print axioms JsProof.Objects.DataViews.size_bound
#print axioms JsProof.Objects.DataViews.located_iff
#print axioms JsProof.Objects.DataViews.span_safe
#print axioms JsProof.Objects.DataViews.detached
#print axioms JsProof.Objects.DataViews.out_of_range
#print axioms JsProof.Objects.DataViews.prepares_iff
#print axioms JsProof.Objects.DataViews.Prepares.unique
#print axioms JsProof.Objects.DataViews.Prepares.safe
#print axioms JsProof.Objects.DataViews.missing_first
#print axioms JsProof.Objects.DataViews.index_first
#print axioms JsProof.Objects.DataViews.get_ignores_value
#print axioms JsProof.Objects.DataViews.value_first
#print axioms JsProof.Objects.DataViews.detached_after_conversion
#print axioms JsProof.Objects.DataViews.getter_missing
#print axioms JsProof.Objects.DataViews.getter_detached
end JsProof.Objects.DataViews


namespace JsProof.Test262.DataViewTable
#print axioms JsProof.Test262.DataViewTable.standard
#print axioms JsProof.Test262.DataViewTable.exact_name
#print axioms JsProof.Test262.DataViewTable.lookup_iff
#print axioms JsProof.Test262.DataViewTable.listed
#print axioms JsProof.Test262.DataViewTable.unique
#print axioms JsProof.Test262.DataViewTable.accessor_exact
#print axioms JsProof.Test262.DataViewTable.slot_iff
#print axioms JsProof.Test262.DataViewTable.disjoint
#print axioms JsProof.Test262.DataViewTable.typed_disjoint
#print axioms JsProof.Test262.DataViewTable.allocated
end JsProof.Test262.DataViewTable


namespace JsProof.Test262.DataViewBrand
#print axioms JsProof.Test262.DataViewBrand.Target.registered
#print axioms JsProof.Test262.DataViewBrand.Target.rejects
#print axioms JsProof.Test262.DataViewBrand.step_iff
#print axioms JsProof.Test262.DataViewBrand.run_iff
#print axioms JsProof.Test262.DataViewBrand.Runs.unique
#print axioms JsProof.Test262.DataViewBrand.Runs.count
#print axioms JsProof.Test262.DataViewBrand.Runs.rejected
#print axioms JsProof.Test262.DataViewBrand.verified_iff
#print axioms JsProof.Test262.DataViewBrand.pass
end JsProof.Test262.DataViewBrand
