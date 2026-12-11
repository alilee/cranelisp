;; Display recap earned by 21-display.cl. Import explicitly.
(deftrait Display
  (show [self] String))
(impl Display Int
  (defn show [x] (int-to-string x)))
(impl Display Float
  (defn show [x] (float-to-string x)))
(impl Display Bool
  (defn show [x] (bool-to-string x)))
