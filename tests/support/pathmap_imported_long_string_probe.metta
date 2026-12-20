!(bind! &probe (new-space))
!(add-atom &probe (atom key "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-extra-tail"))
!(assertEqualToResult
  (match &probe (atom key $x) $x)
  ("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-extra-tail"))
