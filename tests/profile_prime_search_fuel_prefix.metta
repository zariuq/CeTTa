!(import! &self prime/crossdialect/native/search_observation.metta)
(: FuelA (u 0))
(: FuelB (u 0))
(: FuelC (u 0))
; Both searches pay for native proof checking. The larger fuel budget
; extends the same independently checked prefix by one proof.
(: fuel-a1 FuelA)
(: fuel-a2 FuelA)
(: fuel-b FuelB)
(: FuelRule (-> FuelA FuelB FuelC))
(chaining-rule FuelRule)
!(native-search:observe &self (search-inhabitants &self FuelC 1 3500 2))
!(native-search:observe &self (search-inhabitants &self FuelC 1 10000 2))
